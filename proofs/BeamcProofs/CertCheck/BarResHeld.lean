import BeamcProofs.CertCheck.BarPlace

/-!
# BAR-RES-HELD (P1, 12-19): every result of an accepted barrier is held at a place after it

`finish_barrier` refuses a barrier step whose value write is to neither a register nor a `ctx` x
register's word, or that writes a location twice (`barrier_writes_ok`, fail-closed, lead 12-19 08:58).
So each result of a step that gives no memory word a value (`NoMemVal`), bound to the write that uses
it (loop 0 binds every result: `k = results.len`), lands in a register no later write of the step
overwrites, and the register holds it after the step. The check's meaning is
`FinishBarrierRun.barrier_writes_ok_spec`.

* `loop0_used`: loop 0 uses every bound result;
* `loop2_held`: after the write loop, a written register holds its write's value;
* `results_placed`: the composition: a result is held by a register, or at a `ctx` word, and that only if
  the step gives some memory word a value;
* `results_held`: at a step that gives none, by a register.
* `loop0_order` / `results_at`: the results go out in the writes' order, so the one a memory write takes is the fact at
  its address.
-/

namespace BeamcProofs.CertCheck.BarResHeld

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.RegFile
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.BarPlace (Has ctxOff_of)
open BeamcProofs.CertCheck.FinishBarrierRun (CtxXNode NoMemVal barrier_writes_ok_spec ctxXNode_of seg_none)

/-- **Loop 0 uses every bound result**: each of the first `k` results is the value of some write. -/
theorem loop0_used {results : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {k : Usize}
    (h : certcheck_mach.finish_barrier_loop0 results stp.writes (alloc.vec.Vec.new _) 0#usize 0#usize true =
      ok (ws, k, true)) :
    ∀ m (hm : m < results.val.length), m < k.val →
      ∃ j, ∃ (hj : j < ws.val.length), ws.val[j].val = results.val[m] := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec SegWrite × Usize × Usize × Bool) =>
      certcheck_mach.finish_barrier_loop0.body results stp.writes x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => ∀ m (hm : m < results.val.length), m < x.2.1.val →
      ∃ j, ∃ (hj : j < x.1.val.length), x.1.val[j].val = results.val[m])
    (fun (y : alloc.vec.Vec SegWrite × Usize × Bool) => ∀ m (hm : m < results.val.length), m < y.2.1.val →
      ∃ j, ∃ (hj : j < y.1.val.length), y.1.val[j].val = results.val[m])
    ?_ ?_ _ _ (fun m _ h0 => absurd h0 (by simp)) h
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, i2, ok2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    try dsimp only at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ws3, k3, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        -- the new list extends the old one; a result consumed here is its last entry
        have key : ws1.val <+: ws3.val ∧ (k3.val = k1.val ∨
            (k3.val = k1.val + 1 ∧ ∃ (hk : k1.val < results.val.length) (hl : ws1.val.length < ws3.val.length),
              ws3.val[ws1.val.length].val = results.val[k1.val])) := by
          split at hb
          · obtain ⟨l, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            rw [BeamcProofs.Ssa.push_ok _ _ _ hws4]
            exact ⟨List.prefix_append _ _, .inl rfl⟩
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
              rw [BeamcProofs.Ssa.push_ok _ _ _ hws4]
              refine ⟨List.prefix_append _ _, .inr ⟨ek, hxl, by simp, ?_⟩⟩
              rw [List.getElem_append_right (le_refl _)]
              simp
            · have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              exact ⟨List.prefix_refl _, .inl rfl⟩
        obtain ⟨pre, hk⟩ := key
        intro m hm hmk
        have lift : ∀ j (hj : j < ws1.val.length), ∃ (hj' : j < ws3.val.length),
            ws3.val[j] = ws1.val[j] := fun j hj => by
          obtain ⟨t, ht⟩ := pre
          refine ⟨by rw [← ht]; simp; omega, ?_⟩
          simp only [← ht]
          rw [List.getElem_append_left hj]
        rcases hk with hk | ⟨hk, hk1, hl, hv⟩
        · obtain ⟨j, hj, hv⟩ := I m hm (by omega)
          obtain ⟨hj', he⟩ := lift j hj
          exact ⟨j, hj', by rw [he]; exact hv⟩
        · rcases Nat.lt_or_ge m k1.val with hlt2 | hge2
          · obtain ⟨j, hj, hv⟩ := I m hm hlt2
            obtain ⟨hj', he⟩ := lift j hj
            exact ⟨j, hj', by rw [he]; exact hv⟩
          · have : m = k1.val := by omega
            subst this
            exact ⟨_, hl, hv⟩
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, ok2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    try dsimp only at step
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

/-- The writes that take a result: those with a value. -/
def valued (ws : List SegWrite) : Nat := ws.countP fun w => decide (w.val ≠ ssa_sym.sym.NONE)

theorem valued_take {ws : List SegWrite} {i : Nat} (h : i < ws.length) :
    valued (ws.take (i + 1)) = valued (ws.take i) + if ws[i].val ≠ ssa_sym.sym.NONE then 1 else 0 := by
  unfold valued
  rw [List.take_succ_eq_append_getElem h, List.countP_append, List.countP_singleton]
  by_cases e : ws[i].val = ssa_sym.sym.NONE <;> simp [e]

/-- **Loop 0 hands the results out in the writes' order**: a write with a value takes the result of the number of such
writes before it. -/
theorem loop0_order {results : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {k : Usize}
    (h : certcheck_mach.finish_barrier_loop0 results stp.writes (alloc.vec.Vec.new _) 0#usize 0#usize true =
      ok (ws, k, true)) :
    k.val = valued stp.writes.val ∧ ∀ j (hj : j < stp.writes.val.length), stp.writes.val[j].val ≠ ssa_sym.sym.NONE →
      ∃ (hw : j < ws.val.length) (hm : valued (stp.writes.val.take j) < results.val.length),
        ws.val[j].val = results.val[valued (stp.writes.val.take j)] := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec SegWrite × Usize × Usize × Bool) =>
      certcheck_mach.finish_barrier_loop0.body results stp.writes x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => x.2.2.2 = true → x.1.val.length = x.2.2.1.val ∧ x.2.2.1.val ≤ stp.writes.val.length ∧
      x.2.1.val = valued (stp.writes.val.take x.2.2.1.val) ∧
      ∀ j (hj : j < stp.writes.val.length), j < x.2.2.1.val → stp.writes.val[j].val ≠ ssa_sym.sym.NONE →
        ∃ (hw : j < x.1.val.length) (hm : valued (stp.writes.val.take j) < results.val.length),
          x.1.val[j].val = results.val[valued (stp.writes.val.take j)])
    (fun (y : alloc.vec.Vec SegWrite × Usize × Bool) => y.2.2 = true → y.2.1.val = valued stp.writes.val ∧
      ∀ j (hj : j < stp.writes.val.length), stp.writes.val[j].val ≠ ssa_sym.sym.NONE →
        ∃ (hw : j < y.1.val.length) (hm : valued (stp.writes.val.take j) < results.val.length),
          y.1.val[j].val = results.val[valued (stp.writes.val.take j)])
    ?_ ?_ _ _ ?_ h rfl
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, i2, ok2⟩ I step hok2
    dsimp only at I hok2 ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · rename_i hok1
        obtain ⟨len, li, hk, all⟩ := I hok1
        obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw
        obtain ⟨⟨ws3, k3, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        try dsimp only at hok2 ⊢
        have ei := BeamcProofs.Ssa.add1_ok _ _ hi3
        have vt := valued_take hwl
        -- the new entry: a write with a value takes the next result
        have key : ∃ x, ws3.val = ws1.val ++ [x] ∧ k3.val = valued (stp.writes.val.take (i1.val + 1)) ∧
            (stp.writes.val[i1.val].val ≠ ssa_sym.sym.NONE →
              ∃ hm : k1.val < results.val.length, x.val = results.val[k1.val]) := by
          split at hb
          · rename_i hn
            obtain ⟨l, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            refine ⟨_, BeamcProofs.Ssa.push_ok _ _ _ hws4, ?_, fun h => absurd hn h⟩
            rw [vt, if_neg fun h => h hn, hk, Nat.add_zero]
          · rename_i hn
            split at hb
            · obtain ⟨l, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨k4, hk4, hb⟩ := (bind_eq_ok _ _ _).mp hb
              have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
              refine ⟨_, BeamcProofs.Ssa.push_ok _ _ _ hws4, ?_, fun _ => ⟨hxl, rfl⟩⟩
              rw [vt, if_pos hn, BeamcProofs.Ssa.add1_ok _ _ hk4, hk]
            · have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, -, rfl⟩ := e
              simp at hok2
        obtain ⟨x, hws3, hk3, hx⟩ := key
        refine ⟨by rw [hws3, List.length_append, len, ei]; rfl, by omega, by rw [hk3, ei], fun j hj hji hv => ?_⟩
        have hj3 : j < ws3.val.length := by
          rw [hws3, List.length_append, len]
          simp only [List.length_cons, List.length_nil]
          omega
        rcases Nat.lt_or_ge j i1.val with lt | ge
        · obtain ⟨hw1, hm, e⟩ := all j hj lt hv
          refine ⟨hj3, hm, ?_⟩
          rw [List.getElem_of_eq hws3 hj3, List.getElem_append_left hw1]
          exact e
        · obtain rfl : j = i1.val := by omega
          obtain ⟨hm, e⟩ := hx hv
          refine ⟨hj3, by rw [← hk]; exact hm, ?_⟩
          rw [List.getElem_of_eq hws3 hj3, List.getElem_append_right (by omega)]
          simp only [len, Nat.sub_self, List.getElem_cons_zero, e, hk]
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, ok2⟩ I step hok2
    dsimp only at I hok2 ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ws3, k3, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        simp_all
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨-, li, hk, all⟩ := I hok2
      have el : i1.val = stp.writes.val.length := by
        have : ¬ i1.val < stp.writes.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega
      refine ⟨by rw [hk, el, List.take_length], fun j hj hv => all j hj (by omega) hv⟩
  · intro _
    exact ⟨by simp, by simp, by simp [valued], fun j _ h => absurd h (by simp)⟩

/-- **After the write loop, a written register holds its write's value** (no write of the step
names a register twice, `barrier_writes_ok`). -/
theorem loop2_held {ws : alloc.vec.Vec SegWrite} {ar0 ar2 : Arena} {st0 st3 : MState}
    (hs : Sorted st0.regs.val)
    (uniq : ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
      ∀ j (hj : j < ws.val.length), j < i → ws.val[j].loc ≠ .Reg c)
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws true 0#usize = ok (ar2, st3)) :
    ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
      ws.val[i].val ≠ ssa_sym.sym.NONE → RegHolds st3 c.val ws.val[i].val.val := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws true x.1 x.2.1 x.2.2)
    (fun x => Sorted x.2.1.regs.val ∧ ∀ i (hi : i < ws.val.length), i < x.2.2.val → ∀ c,
      ws.val[i].loc = .Reg c → ws.val[i].val ≠ ssa_sym.sym.NONE → RegHolds x.2.1 c.val ws.val[i].val.val)
    (fun (y : Arena × MState) => ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
      ws.val[i].val ≠ ssa_sym.sym.NONE → RegHolds y.2 c.val ws.val[i].val.val)
    ?_ ?_ _ _ ⟨hs, fun i _ h0 => absurd h0 (by simp)⟩ h
  · rintro ⟨ar1, st1, j⟩ ⟨ar1', st1', j'⟩ ⟨srt, I⟩ step
    dsimp only at srt I ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    try dsimp only at step
    (try dsimp only at step) <;> split at step
    · rename_i hlt
      have hlt' : j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hlt
      (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw
        obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨st4, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have ej := BeamcProofs.Ssa.add1_ok _ _ hj4
        have hval : ws.val[j.val].val ≠ ssa_sym.sym.NONE → v = ws.val[j.val].val := by
          intro hn
          split at hv
          · rename_i hn'; exact absurd hn' hn
          · have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            exact e.2.symm
        cases hloc : ws.val[j.val].loc with
        | Reg r =>
          rw [hloc] at hst
          dsimp only at hst
          obtain ⟨srt2, -, iff2⟩ := reg_set_spec srt hst
          refine ⟨srt2, fun i hi hij c hic hin => ?_⟩
          rw [ej] at hij
          rcases Nat.lt_or_ge i j.val with hlt2 | hge2
          · have hne : c.val ≠ r.val := by
              intro hcr
              have : c = r := UScalar.eq_of_val_eq hcr
              subst this
              exact uniq j.val hlt' c hloc i hi hlt2 hic
            exact (iff2 _ _).mpr (.inr ⟨hne, I i hi hlt2 c hic hin⟩)
          · have : i = j.val := by omega
            subst this
            rw [hloc] at hic
            cases hic
            exact (iff2 _ _).mpr (.inl ⟨rfl, by rw [hval hin]⟩)
        | Mem a wd =>
          rw [hloc] at hst
          dsimp only at hst
          cases Result.ok_injective hst
          refine ⟨srt, fun i hi hij c hic hin => ?_⟩
          rw [ej] at hij
          rcases Nat.lt_or_ge i j.val with hlt2 | hge2
          · exact I i hi hlt2 c hic hin
          · have : i = j.val := by omega
            subst this
            rw [hloc] at hic; cases hic
        | Flags =>
          rw [hloc] at hst
          dsimp only at hst
          cases Result.ok_injective hst
          refine ⟨srt, fun i hi hij c hic hin => ?_⟩
          rw [ej] at hij
          rcases Nat.lt_or_ge i j.val with hlt2 | hge2
          · exact I i hi hlt2 c hic hin
          · have : i = j.val := by omega
            subst this
            rw [hloc] at hic; cases hic
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ar1, st1, j⟩ ⟨ar1', st1'⟩ ⟨srt, I⟩ step
    dsimp only at srt I ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    try dsimp only at step
    (try dsimp only at step) <;> split at step
    · rename_i hlt
      (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨st4, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · rename_i hok0
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact absurd rfl hok0
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro i hi c hic hin
      have hge' : ¬ j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hge
      exact I i hi (by omega) c hic hin

set_option maxHeartbeats 3000000 in
/-- **BAR-RES-HELD**: after an accepted `finish_barrier`, every result (a node, not `NONE`) is held
by a register of the state after it, or at the `ctx` word a write of the step gave it to. -/
theorem results_placed {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    (nonNone : ∀ t ∈ results.val, t ≠ ssa_sym.sym.NONE) :
    ∀ t ∈ results.val, (∃ e ∈ st'.regs.val, e.2 = t) ∨
      ((∃ stp, s.steps.val[step.val]? = some stp ∧ ¬ NoMemVal stp.writes.val) ∧
        ∃ off, Has (wArena ar) st' (.ctx off) t.val) := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp
  try dsimp only at h
  obtain ⟨bw, hbw, h⟩ := (bind_eq_ok _ _ _).mp h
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
      have bind := FinishBarrier.loop0_spec h0
      have used := loop0_used h0
      cases o with
      | none =>
        have e := Result.ok_injective h
        simp at e
      | some c =>
        try dsimp only at h
        obtain ⟨nc, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨Tnk, rfl⟩ : ∃ Tnk, st2a = { st1 with terms := Tnk } := by
          split at hnk
          · obtain ⟨T', -, heq⟩ := FinishBarrier.name_known_shape hnk
            exact ⟨T', heq⟩
          · exact ⟨st1.terms, (Result.ok_injective hnk).symm⟩
        obtain ⟨st2, hst2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cm, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st3⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        have hiv : (UScalar.cast .Usize step).val = step.val := by simp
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
        obtain ⟨ie, ve, hie, hve, est2⟩ := FinishBarrier.new_epoch_eq hst2
        have hs0 : Sorted st2.regs.val := by
          rw [est2]; exact srt1
        have wok := barrier_writes_ok_spec hbw
        simp only [BeamcProofs.Ssa.deref_val] at wok
        obtain ⟨len, -, -, all⟩ := bind
        have uniq : ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
            ∀ j (hj : j < ws.val.length), j < i → ws.val[j].loc ≠ .Reg c := by
          intro i hi c hc j hj hji
          have hi' : i < stp.writes.val.length := len ▸ hi
          have hj' : j < stp.writes.val.length := len ▸ hj
          rw [(all i hi hi').1] at hc
          rw [(all j hj hj').1]
          exact (wok i hi').2.1 c hc j hj' hji
        have w := FinishBarrier.loop2_spec (st0 := { st2 with
          flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm }) rfl hs0 h2
        have hmem := FinishBarrier.barrierMem_spec hcm
        rw [BeamcProofs.Ssa.deref_val] at hmem
        have held := loop2_held (st0 := { st2 with
          flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm }) hs0 uniq h2
        intro t ht
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
        have hkv : k.val = results.val.length := by rw [hk]; simp [Slice.len]
        obtain ⟨j, hj, hjv⟩ := used m hm (by omega)
        have hj' : j < stp.writes.val.length := len ▸ hj
        have hne : ws.val[j].val ≠ ssa_sym.sym.NONE := by
          rw [hjv]; exact nonNone _ (List.getElem_mem hm)
        have hne' : stp.writes.val[j].val ≠ ssa_sym.sym.NONE := fun h0 => hne ((all j hj hj').2.1 h0)
        cases hl : stp.writes.val[j].loc with
        | Reg cr =>
          have hcw : ws.val[j].loc = .Reg cr := by rw [(all j hj hj').1]; exact hl
          obtain ⟨e, he, -, h2e⟩ := held j hj cr hcw hne
          exact .inl ⟨e, he, UScalar.eq_of_val_eq (by rw [h2e, hjv])⟩
        | Flags => exact absurd hl ((wok j hj').1 hne')
        | Mem a wd =>
          have hcw : ws.val[j].loc = .Mem a wd := by rw [(all j hj hj').1]; exact hl
          obtain ⟨-, -, hx⟩ := (wok j hj').2.2 a wd hl
          obtain ⟨off, ho⟩ := ctxOff_of (ctxXNode_of hx)
          have em : st3.mem = cm := congrArg certcheck_mach.MState.mem w.2.1
          refine .inr ⟨⟨stp, hidx, fun n => hne' ((n _ (List.getElem_mem hj') _ _ hl).trans seg_none)⟩, off, (a, wd, results.val[m]), ?_, ho, rfl⟩
          show (a, wd, results.val[m]) ∈ st3.mem.val
          rw [em, hmem]
          exact List.mem_append_right _ (FinishBarrier.mem_memWrites.mpr ⟨j, hj, hcw, hjv⟩)
    · have e := Result.ok_injective h
      simp at e
  · have e := Result.ok_injective h
    simp at e

set_option maxHeartbeats 3000000 in
/-- **A result written to memory is there after the barrier**: there are as many results as writes with a value, and the
one a memory write takes is the memory fact at its address. -/
theorem results_at {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    {stp : opt_verify.seg.SymStep} (hstp : s.steps.val[step.val]? = some stp) :
    results.val.length = valued stp.writes.val ∧
    ∀ j (hj : j < stp.writes.val.length) a wd, stp.writes.val[j].loc = .Mem a wd →
      CtxXNode ar a.val ∧ stp.writes.val[j].val ≠ ssa_sym.sym.NONE ∧
        ∃ hm : valued (stp.writes.val.take j) < results.val.length,
          (a, wd, results.val[valued (stp.writes.val.take j)]) ∈ st'.mem.val := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp', hstp', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp'
  have hidx : s.steps.val[step.val]? = some stp' := by
    have hiv : (UScalar.cast .Usize step).val = step.val := by simp
    have hiv' : i.val = step.val := by
      rw [← hiv]
      first
        | (cases hi; rfl)
        | (simp only [lift, ok.injEq] at hi; rw [hi])
        | (simp at hi; rw [hi])
        | (simp at hi; rw [← hi])
    rw [estp, ← hiv']; exact List.getElem?_eq_getElem hil
  obtain rfl : stp = stp' := Option.some.inj (hstp.symm.trans hidx)
  try dsimp only at h
  obtain ⟨bw, hbw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases bw with
  | false => simp at h
  | true =>
  try simp only [↓reduceIte] at h
  obtain ⟨⟨ws, k, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = ok (true, ar', st', cur') at h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hok1
  subst hok1
  change (if k = results.len then _ else _) = ok (true, ar', st', cur') at h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hk
  try dsimp only at h
  obtain ⟨⟨o, ar1, st1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨len, -, -, all⟩ := FinishBarrier.loop0_spec h0
  obtain ⟨hkv, order⟩ := loop0_order h0
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some c =>
    try dsimp only at h
    obtain ⟨nc, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st2a, hnk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨Tnk, -, rfl⟩ : ∃ Tnk,
        (∀ x ∈ Tnk.val, x ∈ st1.terms.val ∨ (∃ e ∈ st1.regs.val, e.2 = x) ∨ (∃ c ∈ st1.mem.val, c.2.2 = x)) ∧
        st2a = { st1 with terms := Tnk } := by
      split at hnk
      · exact FinishBarrier.name_known_shape hnk
      · exact ⟨st1.terms, fun _ h => .inl h, (Result.ok_injective hnk).symm⟩
    obtain ⟨st2, hst2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cm, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, st3⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    have srt1 := sorted stp c ar1 st1 _ hidx hg
    obtain ⟨ie, ve, hie, hve, est2⟩ := FinishBarrier.new_epoch_eq hst2
    have hs0 : Sorted st2.regs.val := by
      rw [est2]; exact srt1
    have wok := barrier_writes_ok_spec hbw
    simp only [BeamcProofs.Ssa.deref_val] at wok
    have w := FinishBarrier.loop2_spec (st0 := { st2 with
      flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm }) rfl hs0 h2
    have hm := FinishBarrier.barrierMem_spec hcm
    rw [BeamcProofs.Ssa.deref_val] at hm
    have hkl : k.val = results.val.length := by rw [hk]; simp [Slice.len]
    refine ⟨hkl.symm.trans hkv, fun j hj a wd hl => ?_⟩
    obtain ⟨hne, -, hx⟩ := (wok j hj).2.2 a wd hl
    obtain ⟨hw, hm1, hval⟩ := order j hj hne
    refine ⟨ctxXNode_of hx, hne, hm1, ?_⟩
    have em : st3.mem = cm := congrArg certcheck_mach.MState.mem w.2.1
    have hcw : ws.val[j].loc = .Mem a wd := by rw [(all j hw hj).1]; exact hl
    show (a, wd, results.val[valued (stp.writes.val.take j)]) ∈ st3.mem.val
    rw [em, hm]
    exact List.mem_append_right _ (FinishBarrier.mem_memWrites.mpr ⟨j, hw, hcw, hval⟩)

/-- **Every result is held at some place.** -/
theorem results_has {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    (nonNone : ∀ t ∈ results.val, t ≠ ssa_sym.sym.NONE) :
    ∀ t ∈ results.val, ∃ p, Has (wArena ar) st' p t.val := by
  intro t ht
  rcases results_placed h sorted nonNone t ht with ⟨e, he, rfl⟩ | ⟨-, off, ho⟩
  · exact ⟨_, Has.of_reg he⟩
  · exact ⟨_, ho⟩

/-- **Every result is held by a register**, when the step gives no memory word a value. -/
theorem results_held {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    (nonNone : ∀ t ∈ results.val, t ≠ ssa_sym.sym.NONE)
    (noMem : ∀ stp, s.steps.val[step.val]? = some stp → NoMemVal stp.writes.val) :
    ∀ t ∈ results.val, ∃ e ∈ st'.regs.val, e.2 = t := fun t ht =>
  (results_placed h sorted nonNone t ht).resolve_right fun ⟨⟨stp, hs, hn⟩, _⟩ => hn (noMem stp hs)

end BeamcProofs.CertCheck.BarResHeld
