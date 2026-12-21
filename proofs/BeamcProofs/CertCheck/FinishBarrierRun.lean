import BeamcProofs.CertCheck.FinishBarrier

/-!
# One `finish_barrier` run, by its parts (P3, 12-19, for BAR-GC-MACH)

* `FinishRun` / `finish_barrier_spec1`: `FinishOut` (`finish_barrier_spec`) with the write loop's
  equation kept, so that a premise can name the run's own parts (`BarGcPrem`);
* `freshOne_of_loop2`: a node at or above a bound that the write loop's registers hold is held by
  one register (a `NONE` write takes a new `Fresh` above every node a register holds).

`FinishRun` also keeps `sorted`'s register table (FINISH-BARRIER-SORTED) at the boundary's result.
-/

namespace BeamcProofs.CertCheck.FinishBarrierRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.RegFile
open BeamcProofs.Ssa (bind_eq_ok)

/-- At most one register holds a node at or above `n`. -/
def OneAbove (st : MState) (n : Nat) : Prop :=
  ∀ r1 r2 y, RegHolds st r1 y → RegHolds st r2 y → n ≤ y → r1 = r2

/-- The write loop's invariant for `OneAbove`: the registers hold nodes of the arena, and a node
at or above `n` is held by one register (without overflow). -/
def LoopOne (ar0 : Arena) (n : Nat) (ar : Arena) (st : MState) : Prop :=
  Sorted st.regs.val ∧ ar0.nodes.val.length ≤ ar.nodes.val.length ∧
  (ar.overflow = false → (∀ r y, RegHolds st r y → y < ar.nodes.val.length) ∧ OneAbove st n)

set_option maxHeartbeats 2000000 in
/-- **A new `Fresh` is held by one register** (`freshOne`): over `finish_barrier`'s write loop,
from registers holding arena nodes with at most one holding each node at or above `n`, writes
whose values (other than `NONE`) lie below `n`, the registers after the loop hold each node at or
above `n` in one register (without overflow). -/
theorem freshOne_of_loop2 {ws : alloc.vec.Vec SegWrite} {ar0 ar2 : Arena} {st0 st3 : MState}
    {ok0 ok2 : Bool} {n : Nat} (hs : Sorted st0.regs.val) (hn : n ≤ ar0.nodes.val.length)
    (below : ∀ r y, RegHolds st0 r y → y < ar0.nodes.val.length) (one0 : OneAbove st0 n)
    (vals : ∀ j (hj : j < ws.val.length), ws.val[j].val ≠ ssa_sym.sym.NONE → ws.val[j].val.val < n)
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws ok0 0#usize = ok (ar2, st3, ok2))
    (no : ar2.overflow = false) : OneAbove st3 n := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine (BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Bool × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => LoopOne ar0 n x.1 x.2.1)
    (fun y => y.1.overflow = false → OneAbove y.2.1 n)
    ?_ ?_ _ _ ?_ h) no
  · rintro ⟨ar1, st1, ok1, j⟩ ⟨ar1', st1', ok1', j'⟩ I step
    dsimp only at I ⊢
    obtain ⟨srt, len1, inv⟩ := I
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      have hlt' : j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hlt
      split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw
        obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨st4, ok4⟩, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        try dsimp only
        -- the value: below `n`, or (without overflow) the new node at the old arena's length
        have hval : ar1.nodes.val.length ≤ ar3.nodes.val.length ∧
            (ar3.overflow = false → ar1.overflow = false) ∧
            (ar3.overflow = false → (v.val < n ∧ ar3 = ar1) ∨
              (v.val = ar1.nodes.val.length ∧ ar3.nodes.val.length = ar1.nodes.val.length + 1)) := by
          split at hv
          · rename_i hnone
            obtain ⟨⟨v1, ar5⟩, hfr, hv⟩ := (bind_eq_ok _ _ _).mp hv
            have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨fpre, fov, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hfr
            refine ⟨fpre.length_le, fun h3 => ?_, fun h3 => .inr ?_⟩
            · cases h1 : ar1.overflow
              · rfl
              · rw [fov h1] at h3; cases h3
            · obtain ⟨hid, hnodes⟩ := fresh_node hfr h3
              exact ⟨hid, by rw [hnodes]; simp⟩
          · rename_i hnone
            have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨le_refl _, id, fun _ => .inl ⟨vals j.val hlt' hnone, rfl⟩⟩
        cases hloc : ws.val[j.val].loc with
        | Reg r =>
          rw [hloc] at hst
          dsimp only at hst
          obtain ⟨st2, hrs, hst⟩ := (bind_eq_ok _ _ _).mp hst
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨srt2, -, iff2⟩ := reg_set_spec srt hrs
          refine ⟨srt2, le_trans len1 hval.1, fun h3 => ?_⟩
          obtain ⟨bl, one⟩ := inv (hval.2.1 h3)
          refine ⟨fun r' y hr => ?_, fun r1 r2 y h1 h2 hy => ?_⟩
          · rcases (iff2 r' y).mp hr with ⟨-, rfl⟩ | ⟨-, hr1⟩
            · rcases hval.2.2 h3 with ⟨hlt3, rfl⟩ | ⟨hv3, hl3⟩
              · exact lt_of_lt_of_le hlt3 (le_trans hn (le_trans len1 (le_refl _)))
              · omega
            · exact lt_of_lt_of_le (bl r' y hr1) hval.1
          · rcases (iff2 r1 y).mp h1 with ⟨e1, hy1⟩ | ⟨ne1, hr1⟩ <;>
              rcases (iff2 r2 y).mp h2 with ⟨e2, hy2⟩ | ⟨ne2, hr2⟩
            · rw [e1, e2]
            · -- the new value is held by `r1 = r` only: no old register holds it
              exfalso
              rcases hval.2.2 h3 with ⟨hlt3, -⟩ | ⟨hv3, -⟩
              · omega
              · have := bl r2 _ hr2; omega
            · exfalso
              rcases hval.2.2 h3 with ⟨hlt3, -⟩ | ⟨hv3, -⟩
              · omega
              · have := bl r1 y hr1; omega
            · exact one r1 r2 y hr1 hr2 hy
        | Mem a wd =>
          rw [hloc] at hst
          dsimp only at hst
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨srt, le_trans len1 hval.1, fun h3 => ?_⟩
          obtain ⟨bl, one⟩ := inv (hval.2.1 h3)
          exact ⟨fun r' y hr => lt_of_lt_of_le (bl r' y hr) hval.1, one⟩
        | Flags =>
          rw [hloc] at hst
          dsimp only at hst
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨srt, le_trans len1 hval.1, fun h3 => ?_⟩
          obtain ⟨bl, one⟩ := inv (hval.2.1 h3)
          exact ⟨fun r' y hr => lt_of_lt_of_le (bl r' y hr) hval.1, one⟩
      · have e := Result.ok_injective step
        simp only [reduceCtorEq] at e
    · have e := Result.ok_injective step
      simp only [reduceCtorEq] at e
  · rintro ⟨ar1, st1, ok1, j⟩ ⟨ar1', st1', ok1'⟩ I step hno
    dsimp only at I hno ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨st4, ok4⟩, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact (I.2.2 hno).2
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact (I.2.2 hno).2
  · exact ⟨hs, le_refl _, fun _ => ⟨below, one0⟩⟩

open BeamcProofs.CertCheck.FinishBarrier (WritesInv loop0_spec loop1_zero loop2_spec new_epoch_eq)

/-- **Loop 0 binds the results in order** (BAR-RES-NEW `resOne`): write `j` with a value takes
result `f j`, and later valued writes take later results. -/
def Mono (results : Slice U32) (ws : List SegWrite) (k : Nat) : Prop :=
  ∃ f : Nat → Nat, ∀ j (hj : j < ws.length), ws[j].val ≠ ssa_sym.sym.NONE →
    f j < k ∧ (∃ hm : f j < results.val.length, ws[j].val = results.val[f j]) ∧
    ∀ j' (hj' : j' < ws.length), j' < j → ws[j'].val ≠ ssa_sym.sym.NONE → f j' < f j

theorem mono_append {results : Slice U32} {ws : List SegWrite} {k : Nat} (I : Mono results ws k)
    (x : SegWrite) (hx : x.val = ssa_sym.sym.NONE) : Mono results (ws ++ [x]) k := by
  obtain ⟨f, hf⟩ := I
  refine ⟨f, fun j hj hn => ?_⟩
  by_cases hjl : j < ws.length
  · simp only [List.getElem_append_left hjl] at hn ⊢
    obtain ⟨h1, h2, h3⟩ := hf j hjl hn
    refine ⟨h1, h2, fun j' hj' hlt hn' => ?_⟩
    simp only [List.getElem_append_left (show j' < ws.length by omega)] at hn'
    exact h3 j' (by omega) hlt hn'
  · have : j = ws.length := by simp at hj; omega
    subst this
    simp [hx] at hn

theorem mono_append_res {results : Slice U32} {ws : List SegWrite} {k : Nat} (I : Mono results ws k)
    (x : SegWrite) (hk : k < results.val.length) (hx : x.val = results.val[k]) :
    Mono results (ws ++ [x]) (k + 1) := by
  obtain ⟨f, hf⟩ := I
  refine ⟨fun j => if j = ws.length then k else f j, fun j hj hn => ?_⟩
  by_cases hjl : j < ws.length
  · simp only [List.getElem_append_left hjl] at hn ⊢
    obtain ⟨h1, ⟨hm, h2⟩, h3⟩ := hf j hjl hn
    have hne : j ≠ ws.length := by omega
    simp only [hne, ↓reduceIte]
    refine ⟨by omega, ⟨hm, h2⟩, fun j' hj' hlt hn' => ?_⟩
    have hne' : j' ≠ ws.length := by omega
    simp only [hne', ↓reduceIte]
    simp only [List.getElem_append_left (show j' < ws.length by omega)] at hn'
    exact h3 j' (by omega) hlt hn'
  · have : j = ws.length := by simp at hj; omega
    subst this
    have hv : (ws ++ [x])[ws.length].val = results.val[k] := by simp [hx]
    simp only [↓reduceIte]
    refine ⟨by omega, ⟨hk, hv⟩, fun j' hj' hlt hn' => ?_⟩
    have hne' : j' ≠ ws.length := by omega
    simp only [hne', ↓reduceIte]
    simp only [List.getElem_append_left hlt] at hn'
    exact (hf j' hlt hn').1

theorem Mono.inj {results : Slice U32} {ws : List SegWrite} {k : Nat} (I : Mono results ws k)
    {P : U32 → Prop}
    (nd : ∀ m1 m2 (h1 : m1 < results.val.length) (h2 : m2 < results.val.length),
      results.val[m1] = results.val[m2] → P results.val[m1] → m1 = m2)
    {j1 j2 : Nat} (h1 : j1 < ws.length) (h2 : j2 < ws.length)
    (hn : ws[j1].val ≠ ssa_sym.sym.NONE) (hp : P ws[j1].val) (he : ws[j1].val = ws[j2].val) :
    j1 = j2 := by
  obtain ⟨f, hf⟩ := I
  have hn2 : ws[j2].val ≠ ssa_sym.sym.NONE := he ▸ hn
  obtain ⟨-, ⟨m1, e1⟩, -⟩ := hf j1 h1 hn
  obtain ⟨-, ⟨m2, e2⟩, -⟩ := hf j2 h2 hn2
  have hv : results.val[f j1] = results.val[f j2] := by rw [← e1, ← e2, he]
  have hp' : P results.val[f j1] := e1 ▸ hp
  have hfeq := nd _ _ m1 m2 hv hp'
  rcases Nat.lt_trichotomy j1 j2 with hlt | heq | hgt
  · have := (hf j2 h2 hn2).2.2 j1 h1 hlt hn
    omega
  · exact heq
  · have := (hf j1 h1 hn).2.2 j2 h2 hgt hn2
    omega

/-- Loop 0 of `finish_barrier` is `Mono`. -/
theorem loop0_mono {results : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {k : Usize}
    (h : certcheck_mach.finish_barrier_loop0 results stp.writes (alloc.vec.Vec.new _) 0#usize 0#usize true =
      ok (ws, k, true)) :
    Mono results ws.val k.val := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec SegWrite × Usize × Usize × Bool) =>
      certcheck_mach.finish_barrier_loop0.body results stp.writes x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => Mono results x.1.val x.2.1.val)
    (fun (y : alloc.vec.Vec SegWrite × Usize × Bool) => Mono results y.1.val y.2.1.val)
    ?_ ?_ _ _ ⟨fun _ => 0, fun j hj => by simp at hj⟩ h
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, i2, ok2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    dsimp only at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ws3, k3, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        split at hb
        · obtain ⟨l, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          rw [BeamcProofs.Ssa.push_ok _ _ _ hws4]
          exact mono_append I _ rfl
        · split at hb
          · rename_i _ hkl
            obtain ⟨l, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨k4, hk4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
            have ek := BeamcProofs.Ssa.add1_ok _ _ hk4
            rw [BeamcProofs.Ssa.push_ok _ _ _ hws4, ek]
            exact mono_append_res I _ hxl rfl
          · have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            exact I
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, ok2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    dsimp only at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ws3, k3, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact I
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact I

/-- **One accepted `finish_barrier` run**, by its parts (`FinishOut`'s, and the write loop's
equation, which `freshOne` reads). -/
def FinishRun (s : opt_verify.seg.Segment) (ar : Arena) (st : MState) (step : U32)
    (results terms : Slice U32) (ar' : Arena) (st' : MState) (stp : opt_verify.seg.SymStep)
    (ws : alloc.vec.Vec SegWrite) (c : alloc.vec.Vec (U32 × U8 × U32)) (ar1 : Arena) (st1 : MState)
    (st2 : MState) (v : alloc.vec.Vec U32) (st3 : MState) : Prop :=
  s.steps.val[step.val]? = some stp ∧
  certcheck_mach.barrier_gc_step ar st stp.kind (alloc.vec.Vec.deref ws) = ok (some c, ar1, st1) ∧
  certcheck_mach.new_epoch st1 = ok st2 ∧
  v.val = st2.terms.val ++ terms.val ∧
  WritesInv ws.val ar1
    { st2 with flags := ssa_sym.sym.NONE, mem := c, terms := v, mem_facts := alloc.vec.Vec.len c }
    ar' st3 true ws.val.length ∧
  (∃ v1 : alloc.vec.Vec (U32 × U32), v1.val = st3.regs.val ∧ st' = { st3 with epoch_regs := v1 }) ∧
  ws.val.length = stp.writes.val.length ∧
  (∀ j (hj : j < ws.val.length) (hj' : j < stp.writes.val.length),
    ws.val[j].loc = stp.writes.val[j].loc ∧
    (stp.writes.val[j].val = ssa_sym.sym.NONE → ws.val[j].val = ssa_sym.sym.NONE) ∧
    (ws.val[j].val ≠ ssa_sym.sym.NONE → ws.val[j].val ∈ results.val)) ∧
  certcheck_mach.finish_barrier_loop2 ar1
    { st2 with flags := ssa_sym.sym.NONE, mem := c, terms := v, mem_facts := alloc.vec.Vec.len c }
    ws true 0#usize = ok (ar', st3, true) ∧
  Sorted st1.regs.val ∧
  -- loop 0 binds the results in order (BAR-RES-NEW `resOne`)
  ∃ k, Mono results ws.val k

/-- A run is a `FinishOut`. -/
theorem FinishRun.out {s : opt_verify.seg.Segment} {ar : Arena} {st : MState} {step : U32}
    {results terms : Slice U32} {ar' : Arena} {st' : MState} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {ar1 : Arena} {st1 : MState}
    {st2 : MState} {v : alloc.vec.Vec U32} {st3 : MState}
    (h : FinishRun s ar st step results terms ar' st' stp ws c ar1 st1 st2 v st3) :
    FinishBarrier.FinishOut s ar st step results terms ar' st' :=
  ⟨stp, ws, c, ar1, st1, st2, v, st3, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

set_option maxHeartbeats 3000000 in
/-- **An accepted `finish_barrier` is a run** (`finish_barrier_spec` with the write loop's
equation kept). -/
theorem finish_barrier_spec1 {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val) :
    ∃ stp ws c ar1 st1 st2 v st3, FinishRun s ar st step results terms ar' st' stp ws c ar1 st1 st2 v st3 := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp
  try dsimp only at h
  obtain ⟨bw, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases bw with
  | false => simp at h
  | true =>
  try simp only [↓reduceIte] at h
  obtain ⟨⟨ws, k, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = ok (true, ar', st', cur') at h
  split at h
  · rename_i hok1
    subst hok1
    change (if k = results.len then _ else _) = ok (true, ar', st', cur') at h
    split at h
    · rename_i hk
      try dsimp only at h
      obtain ⟨⟨o, ar1, st1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
      have bind := loop0_spec h0
      cases o with
      | none =>
        have e := Result.ok_injective h
        simp at e
      | some c =>
        try dsimp only at h
        obtain ⟨st2, hst2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st3, ok2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, -⟩ := e
        have hiv : (UScalar.cast .Usize step).val = step.val := by simp
        obtain ⟨len, -, -, all⟩ := bind
        obtain ⟨ie, ve, hie, hve, est2⟩ := new_epoch_eq hst2
        have hidx : s.steps.val[step.val]? = some stp := by
          have hiv' : i.val = step.val := by
            rw [← hiv]
            first
              | (cases hi; rfl)
              | (simp only [lift, ok.injEq] at hi; rw [hi])
              | (simp at hi; rw [hi])
              | (simp at hi; rw [← hi])
          rw [estp, ← hiv']; exact List.getElem?_eq_getElem hil
        have srt1 := sorted stp c ar1 st1 _ hidx hg
        have w := loop2_spec (st0 := { st2 with
          flags := ssa_sym.sym.NONE, mem := c, terms := v, mem_facts := alloc.vec.Vec.len c }) rfl (by rw [est2]; exact srt1) h2 rfl
        exact ⟨stp, ws, c, ar1, st1, st2, v, st3, hidx, hg, hst2, loop1_zero hv, w,
          ⟨v1, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv1, rfl⟩, len, all, h2, srt1,
          k.val, loop0_mono h0⟩
    · have e := Result.ok_injective h
      simp at e
  · have e := Result.ok_injective h
    simp at e

end BeamcProofs.CertCheck.FinishBarrierRun
