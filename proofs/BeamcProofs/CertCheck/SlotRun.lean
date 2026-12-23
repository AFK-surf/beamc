import BeamcProofs.CertCheck.SlotIter
import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.SegprodBranch

/-!
# `SLOT-MONO` and `SLOT-MEM-SAME` along a cut path (P2)

The run is the running states `ys j` of a path's target walk (`TgtAt` at every index `j ≤ i`) and the
machine `σ j` the invariant holds with there; its reads are the walk's (`seen`).

* `tgtRun_of_tgtAt`: `TgtAt` at every index is one `TgtRun` (the preamble is a function), so
  `slotMono_tgtAt` is `SLOT-MONO`.
* **`hop_mem`**: a silent hop that keeps the slot keeps the machine memory. `Hop.coh` carries a
  valuation for **any** node pins and keeps them, so it is asked with every node of the arena pinned to
  the word the valuation before the hop gives it: the valuation after it agrees on the written nodes.
* `next_mem`: the same for one step of the run. An event that keeps the slot is a branch (a barrier and
  a `Gc` event raise the epoch, a produced step has no failure test), whose machine hop keeps the reads
  (`BranchHop`).
* **`slotMemSame_run`**: `SLOT-MEM-SAME` along the run, no premise but the invariant's and the hops'.
* **`cmpProphecyAt_upto`**: the run's prophecy at point `j` needs `SLOT-MEM-SAME` up to `j` only. A
  hop's `coh` reads the prophecy at its own point, so the two are proved together by induction on `j`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SlotRun

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SlotStep
open BeamcProofs.CertCheck.CmpProphecyRun
open BeamcProofs.CertCheck.TermCmpWalk
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The prophecy, point by point -/

/-- **The run's prophecy at point `j`**, from `SLOT-MEM-SAME` up to `j`. -/
theorem cmpProphecyAt_upto {R : Nat → Reads} {st : Nat → certcheck_mach.MState} {i j : Nat}
    (mono : SlotMono st i) (hj : j ≤ i) (same : SlotMemSame R st j) :
    CmpProphecyAt (cmOf R st i) (R j) (st j) := by
  classical
  unfold CmpProphecyAt cmOf
  have hex : ∃ j', j' ≤ i ∧ slotOf (st j') = ((st j).epoch.val, (st j).mem.val.length) :=
    ⟨j, hj, rfl⟩
  rw [dif_pos hex]
  congr 1
  have spec := Nat.find_spec hex
  have kle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  exact (mem_of_same_slot (fun k hk => mono k (by omega)) same j kle (Nat.le_refl _) spec.2.symm).symm

/-! ## `TgtAt` at every index is one run -/

/-- **`TgtAt` at every index `j ≤ i`** of one path run is a `TgtRun`. -/
theorem tgtRun_of_tgtAt {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {ys : Nat → WState}
    {pss : Nat → certcheck_mach.path_check.P} {lits : Nat → certcheck_word.Lits}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (ht : ∀ j ≤ i, TgtAt X pi ci ar0 w0 j (ys j) (pss j) (lits j))
    (hy : ∀ j ≤ i, (ys j).2.2.2.2 = true) :
    ∃ x0 ps0, TgtRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      x0 ps0 i ys pss := by
  have h0 := ht 0 (Nat.zero_le _)
  unfold TgtAt at h0
  obtain ⟨_, _, _, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, hal, hpr, htr, hbf, -⟩ := h0
  refine ⟨(ar4, st, { step := 0#u32, choice := 0#u32 },
    certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), startP env rd (lits 0) bf br tr al,
    ⟨rfl, fun j hj => ?_, hy⟩⟩
  have hj' := ht j hj
  unfold TgtAt at hj'
  obtain ⟨_, _, _, w1', ar3', st', env', rd', ar4', br', bf', tr', al', hsr', hal', hpr', htr', hbf', hw⟩ := hj'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hl⟩ := startRun_det hsr hsr'
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hl] at hw
  exact hw

/-- **`SLOT-MONO`** at the walk states `TgtAt` gives. -/
theorem slotMono_tgtAt (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {ys : Nat → WState}
    {pss : Nat → certcheck_mach.path_check.P} {lits : Nat → certcheck_word.Lits}
    (ht : ∀ j ≤ i, TgtAt X pi ci ar0 w0 j (ys j) (pss j) (lits j))
    (hy : ∀ j ≤ i, (ys j).2.2.2.2 = true) : SlotMono (fun j => (ys j).2.1) i := by
  have h0 := ht 0 (Nat.zero_le _)
  unfold TgtAt at h0
  obtain ⟨hpc, -, hs, -⟩ := h0
  obtain ⟨x0, ps0, r⟩ := tgtRun_of_tgtAt hpc hs ht hy
  exact slotMono_run R r

/-! ## Same slot, same memory -/

/-- The walk's reads of the machine have its memory (`seen` changes a register only). -/
theorem seen_mem (X : CutCtx World) (W : SegCalls) (ci : Std.Usize)
    (σ : BeamcProofs.Sim.MachEv.State World) (y : WState) : (seen X W ci σ y).m.mem = σ.m.mem := by
  unfold seen
  split <;> rfl

open Classical in
/-- **A silent hop that keeps the slot keeps the machine memory.** -/
theorem hop_mem {X : CutCtx World} {W : SegCalls} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {lits : certcheck_word.Lits} {psT : certcheck_mach.path_check.P}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y y' : WState}
    (hop : Hop X W ci σt σt' Zn lits psT cm ma s choices y y') (hr : y'.2.2.2.2 = true)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {P : WEnv → Prop}
    (hP : BeamcProofs.CertCheck.Walk.FrameStable P)
    (hW : ∀ E, P E → BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E)
    (tp : TgtPc X W pin ci σt y)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (co : BeamcProofs.CertCheck.Walk.CohAtP P Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin lits (y.1, y.2.1))
    (zi : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (ss : SlotStep y.2.1 y'.2.1) (same : slotOf y'.2.1 = slotOf y.2.1) : σt'.m.mem = σt.m.mem := by
  obtain ⟨b1, bm, b3, b4, E, ρ, φ, hc, o, cv, lt, ll, vw, ci1, ecm, ema, evn, -, hp⟩ := co
  -- every node of the arena pinned to its word before the hop
  obtain ⟨np', ⟨-, -, -, -, E', ρ', φ', hc', -, -, -, -, -, -, -, ema', -, pn', -⟩, -, keep⟩ :=
    hop.coh vn (fun x => if x < y.1.nodes.val.length then some (ρ x) else none) entryCsr pin P hP hW hr tp
      ⟨b1, bm, b3, b4, E, ρ, φ, hc, o, cv, lt, ll, vw, ci1, ecm, ema, evn, (fun x w hx => by
        by_cases hl : x < y.1.nodes.val.length
        · simp only [hl, ↓reduceIte, Option.some.injEq] at hx
          exact ⟨hl, hx⟩
        · simp only [hl, ↓reduceIte] at hx
          cases hx), hp⟩ zi
  have old : ∀ x, x < y.1.nodes.val.length → ρ' x = ρ x := fun x hx =>
    (pn' x (ρ x) (by rw [keep]; simp only [hx, ↓reduceIte])).2
  have ep : y'.2.1.epoch = y.2.1.epoch := UScalar.eq_of_val_eq (congrArg Prod.fst same)
  have h := machMem_eq_of_holds hc.hm hc'.hm ep (mem_eq_of_sameSlot ss same) (by rw [ema', ema])
    (fun e he => ⟨old _ (bm e he).1, old _ (bm e he).2⟩)
  have h' : (seen X W ci σt' y').m.mem = (seen X W ci σt y).m.mem := h
  rwa [seen_mem, seen_mem] at h'

/-- **One step of the run that keeps the slot keeps the machine memory**: `inv` is the invariant at
`y`, `hop` its silent hop and `br` its hop at a branch, as `inv_step` and `invBody_branch` take them. -/
theorem next_mem (R : Reads) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hs : ci.val < X.segs.val.length)
    {choices : Slice Std.U32} {y z : WState} {psT ps1 : certcheck_mach.path_check.P}
    (hn : Next X.segs.val[ci.val] choices y psT z ps1)
    (inv : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hop : Iter X.segs.val[ci.val] choices y z → z.2.2.2.2 = true →
      ∀ Zn, Hop X W ci σt σt' Zn psT.lits psT (cm pi ar0 w0) (ma pi ar0 w0) X.segs.val[ci.val] choices y z)
    (br : ∀ ar st cur step cc taken,
      Iter X.segs.val[ci.val] choices y (ar, st, cur, .Branch step cc taken, false) →
      BranchHop X W pin ci σt σt' y z)
    (same : slotOf z.2.1 = slotOf y.2.1) : σt'.m.mem = σt.m.mem := by
  obtain ⟨Zn, vn, npin, hco, hzi, -, -, -, -, htp⟩ := inv
  cases hn with
  | silent hi hr =>
    exact hop_mem (hop hi hr Zn) hr
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) (fun _ h => h.1) htp hco hzi
      ((Next.silent (ps := psT) hi hr).slot R) same
  | @event ar st cur ev _ ar2 st2 _ cur2 hi ht =>
    have nobad := event_nobad hi ht
    obtain ⟨s1, stop⟩ := iter_slot_of R hi fun _ => nobad
    obtain ⟨stp, hstp, nofl, gcep⟩ := stop rfl
    have epz : st2.epoch.val = y.2.1.epoch.val := congrArg Prod.fst same
    have le1 : y.2.1.epoch.val ≤ st.epoch.val := by
      rcases s1 with ⟨e, -⟩ | l
      · exact Nat.le_of_eq e.symm
      · exact Nat.le_of_lt l
    have nofail : ∀ a b d, ev ≠ .Fails a b d := by
      intro a b d he
      obtain ⟨-, hs', -, -, -, I, -⟩ := htp
      have e : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
        simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]
      exact nofl rfl a b d he ((BeamcProofs.CertCheck.SegprodTrace.step_fails_none I hstp).trans e)
    rcases event_cases ht nobad nofail with ⟨a, b, d, e, rfl⟩ | ⟨k, rfl⟩ | ⟨a, cc, t, rfl⟩
    · exfalso
      have := event_barrier_epoch R ht
      omega
    · exfalso
      have l1 : y.2.1.epoch.val < st.epoch.val := gcep rfl k rfl
      have e2 : st2 = st := event_state ht (by simp)
      rw [e2] at epz
      omega
    · have hb := br _ _ _ _ _ _ hi
      have h : (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m.mem
          = σt.m.mem := congrArg Reads.mem hb.reads
      rwa [seen_mem] at h

/-- **`SLOT-MEM-SAME`** along the run up to `i`: the reads are the walk's (`seen`). `inv`, `hop`, `br` are
asked at each point before `i` as the step proof has them there. -/
theorem slotMemSame_run (R : Reads) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hs : ci.val < X.segs.val.length)
    {choices : Slice Std.U32} {x0 : WState} {ps0 : certcheck_mach.path_check.P} {i : Nat}
    {ys : Nat → WState} {pss : Nat → certcheck_mach.path_check.P}
    (r : TgtRun X.segs.val[ci.val] choices x0 ps0 i ys pss)
    {σs : Nat → State World} {σ : Nat → BeamcProofs.Sim.MachEv.State World}
    (inv : ∀ j < i, InvBody X entryCsr pin c cm ma pw W (σs j) (σ j) pi ci ar0 w0 (ys j) (pss j))
    (hop : ∀ j < i, Iter X.segs.val[ci.val] choices (ys j) (ys (j + 1)) → (ys (j + 1)).2.2.2.2 = true →
      ∀ Zn, Hop X W ci (σ j) (σ (j + 1)) Zn (pss j).lits (pss j) (cm pi ar0 w0) (ma pi ar0 w0) X.segs.val[ci.val]
          choices
        (ys j) (ys (j + 1)))
    (br : ∀ j < i, ∀ ar st cur step cc taken,
      Iter X.segs.val[ci.val] choices (ys j) (ar, st, cur, .Branch step cc taken, false) →
      BranchHop X W pin ci (σ j) (σ (j + 1)) (ys j) (ys (j + 1))) :
    SlotMemSame (fun j => Reads.ofState (seen X W ci (σ j) (ys j)).m) (fun j => (ys j).2.1) i := by
  intro j hj same
  have h := next_mem R hs (r.next hj) (inv j hj) (hop j hj) (br j hj) same
  show (seen X W ci (σ (j + 1)) (ys (j + 1))).m.mem = (seen X W ci (σ j) (ys j)).m.mem
  rw [seen_mem, seen_mem]
  exact h

end BeamcProofs.CertCheck.SlotRun
