import BeamcProofs.CertCheck.FinishBarrierRun

/-!
# BAR-RES-HELD (P1, 12-19): every result of an accepted barrier is held by a register after it

`finish_barrier` refuses a barrier step whose value write is not to a register or that writes a
register twice (`barrier_writes_ok`, fail-closed, lead 12-19 08:58). So each result, bound to the
write that uses it (loop 0 binds every result: `k = results.len`), lands in a register no later
write of the step overwrites, and the register holds it after the step.

* `written_before_spec`, `barrier_write_ok_spec`, `barrier_writes_ok_spec`: the check's meaning;
* `loop0_used`: loop 0 uses every bound result;
* `loop2_held`: after the write loop, a written register holds its write's value;
* `results_held`: the composition (`GcMachBarrier.gcMach_of_barrier`'s `termsHeld`, with the term
  facts among the results, `term_subset`).
-/

namespace BeamcProofs.CertCheck.BarResHeld

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.RegFile
open BeamcProofs.Ssa (bind_eq_ok)

theorem loc_eq_reg_self (c : U32) :
    opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq (.Reg c) (.Reg c) = ok true := by
  simp [opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq, read_discriminant,
    opt_verify.seg.Loc.read_discriminant, core.cmp.impls.PartialEqU32.eq, lift]

/-- `written_before ws i (Reg c) = false`: no write before `i` is to `Reg c`. -/
theorem written_before_spec {ws : Slice SegWrite} {i : Usize} {c : U32}
    (h : certcheck_mach.written_before ws i (.Reg c) = ok false) :
    ∀ j (hj : j < ws.val.length), j < i.val → ws.val[j].loc ≠ .Reg c := by
  unfold certcheck_mach.written_before certcheck_mach.written_before_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Bool × Usize) => certcheck_mach.written_before_loop.body ws i (.Reg c) x.1 x.2)
    (fun x => x.1 = false → ∀ j (hj : j < ws.val.length), j < x.2.val → ws.val[j].loc ≠ .Reg c)
    (fun y => y = false → ∀ j (hj : j < ws.val.length), j < i.val → ws.val[j].loc ≠ .Reg c)
    ?_ ?_ (false, 0#usize) false (fun _ j _ h0 => absurd h0 (by simp)) h rfl
  · rintro ⟨f1, j1⟩ ⟨f2, j2⟩ I step hf2
    dsimp only at I hf2 ⊢
    unfold certcheck_mach.written_before_loop.body at step
    split at step
    · split at step
      · rename_i _ hlt
        obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨f3, hf3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have ej := BeamcProofs.Ssa.add1_ok _ _ hj3
        cases b with
        | true =>
          simp only [↓reduceIte] at hf3
          cases Result.ok_injective hf3
          cases hf2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hf3
          cases Result.ok_injective hf3
          intro j hj hj2 heq
          rcases Nat.lt_or_ge j j1.val with hlt2 | hge2
          · exact I hf2 j hj hlt2 heq
          · have : j = j1.val := by omega
            subst this
            unfold certcheck_mach.write_is_at at hb
            rw [heq, loc_eq_reg_self] at hb
            cases Result.ok_injective hb
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨f1, j1⟩ y I step hy
    dsimp only at I hy ⊢
    unfold certcheck_mach.written_before_loop.body at step
    split at step
    · split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨f3, hf3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro j hj _
        have hge' : ¬ j1.val < ws.val.length := by simpa [Slice.len] using hge
        exact I hy j hj (by omega)
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro j hj hji
      have hge' : ¬ j1.val < i.val := by simpa using hge
      exact I hy j hj (by omega)

/-- What `barrier_write_ok writes i` accepts. -/
theorem barrier_write_ok_spec {writes : Slice SegWrite} {i : Usize}
    (h : certcheck_mach.barrier_write_ok writes i = ok true) :
    ∃ (hi : i.val < writes.val.length),
      (writes.val[i.val].val ≠ ssa_sym.sym.NONE → ∃ c, writes.val[i.val].loc = .Reg c) ∧
      ∀ c, writes.val[i.val].loc = .Reg c → ∀ j (hj : j < writes.val.length), j < i.val →
        writes.val[j].loc ≠ .Reg c := by
  unfold certcheck_mach.barrier_write_ok at h
  obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
  refine ⟨hil, ?_, ?_⟩
  · intro hne
    cases hl : writes.val[i.val].loc with
    | Reg c => exact ⟨c, rfl⟩
    | Mem a wd =>
      rw [hl] at h
      have e := Result.ok_injective h
      simp only [decide_eq_true_eq] at e
      exact absurd e hne
    | Flags =>
      rw [hl] at h
      have e := Result.ok_injective h
      simp only [decide_eq_true_eq] at e
      exact absurd e hne
  · intro c hl j hj hji
    rw [hl] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    cases b with
    | true => simp at e
    | false => exact written_before_spec hb j hj hji

/-- What `barrier_writes_ok writes` accepts: every write. -/
theorem barrier_writes_ok_spec {writes : Slice SegWrite}
    (h : certcheck_mach.barrier_writes_ok writes = ok true) :
    ∀ i (hi : i < writes.val.length),
      (writes.val[i].val ≠ ssa_sym.sym.NONE → ∃ c, writes.val[i].loc = .Reg c) ∧
      ∀ c, writes.val[i].loc = .Reg c → ∀ j (hj : j < writes.val.length), j < i →
        writes.val[j].loc ≠ .Reg c := by
  unfold certcheck_mach.barrier_writes_ok certcheck_mach.barrier_writes_ok_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Bool × Usize) => certcheck_mach.barrier_writes_ok_loop.body writes x.1 x.2)
    (fun x => x.1 = true → ∀ i (hi : i < writes.val.length), i < x.2.val →
      (writes.val[i].val ≠ ssa_sym.sym.NONE → ∃ c, writes.val[i].loc = .Reg c) ∧
      ∀ c, writes.val[i].loc = .Reg c → ∀ j (hj : j < writes.val.length), j < i →
        writes.val[j].loc ≠ .Reg c)
    (fun y => y = true → ∀ i (hi : i < writes.val.length),
      (writes.val[i].val ≠ ssa_sym.sym.NONE → ∃ c, writes.val[i].loc = .Reg c) ∧
      ∀ c, writes.val[i].loc = .Reg c → ∀ j (hj : j < writes.val.length), j < i →
        writes.val[j].loc ≠ .Reg c)
    ?_ ?_ (true, 0#usize) true (fun _ i _ h0 => absurd h0 (by simp)) h rfl
  · rintro ⟨o1, i1⟩ ⟨o2, i2⟩ I step ho2
    dsimp only at I ho2 ⊢
    unfold certcheck_mach.barrier_writes_ok_loop.body at step
    split at step
    · obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have ei := BeamcProofs.Ssa.add1_ok _ _ hi3
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ho3
        cases Result.ok_injective ho3
        cases ho2
      | true =>
        simp only [↓reduceIte] at ho3
        cases Result.ok_injective ho3
        obtain ⟨hil, s1, s2⟩ := barrier_write_ok_spec hb
        intro i hi hii
        rcases Nat.lt_or_ge i i1.val with hlt2 | hge2
        · exact I ho2 i hi hlt2
        · have : i = i1.val := by omega
          subst this
          exact ⟨s1, s2⟩
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨o1, i1⟩ y I step hy
    dsimp only at I hy ⊢
    unfold certcheck_mach.barrier_writes_ok_loop.body at step
    split at step
    · obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp at e
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro i hi
      have hge' : ¬ i1.val < writes.val.length := by simpa [Slice.len] using hge
      exact I hy i hi (by omega)

/-- **Loop 0 uses every bound result**: each of the first `k` results is the value of some write. -/
theorem loop0_used {results : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {k : Usize}
    (h : certcheck_mach.finish_barrier_loop0 results stp.writes (alloc.vec.Vec.new _) 0#usize 0#usize true =
      ok (ws, k, true)) :
    ∀ m (hm : m < results.val.length), m < k.val →
      ∃ j (hj : j < ws.val.length), ws.val[j].val = results.val[m] := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec SegWrite × Usize × Usize × Bool) =>
      certcheck_mach.finish_barrier_loop0.body results stp.writes x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => ∀ m (hm : m < results.val.length), m < x.2.1.val →
      ∃ j (hj : j < x.1.val.length), x.1.val[j].val = results.val[m])
    (fun (y : alloc.vec.Vec SegWrite × Usize × Bool) => ∀ m (hm : m < results.val.length), m < y.2.1.val →
      ∃ j (hj : j < y.1.val.length), y.1.val[j].val = results.val[m])
    ?_ ?_ _ _ (fun m _ h0 => absurd h0 (by simp)) h
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, i2, ok2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    dsimp only at step
    split at step
    · split at step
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
    dsimp only at step
    split at step
    · split at step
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

/-- **After the write loop, a written register holds its write's value** (no write of the step
names a register twice, `barrier_writes_ok`). -/
theorem loop2_held {ws : alloc.vec.Vec SegWrite} {ar0 ar2 : Arena} {st0 st3 : MState}
    {ok2 : Bool} (hs : Sorted st0.regs.val)
    (uniq : ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
      ∀ j (hj : j < ws.val.length), j < i → ws.val[j].loc ≠ .Reg c)
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws true 0#usize = ok (ar2, st3, ok2)) :
    ok2 = true → ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
      ws.val[i].val ≠ ssa_sym.sym.NONE → RegHolds st3 c.val ws.val[i].val.val := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Bool × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => Sorted x.2.1.regs.val ∧ ∀ i (hi : i < ws.val.length), i < x.2.2.2.val → ∀ c,
      ws.val[i].loc = .Reg c → ws.val[i].val ≠ ssa_sym.sym.NONE → RegHolds x.2.1 c.val ws.val[i].val.val)
    (fun (y : Arena × MState × Bool) => y.2.2 = true → ∀ i (hi : i < ws.val.length) c, ws.val[i].loc = .Reg c →
      ws.val[i].val ≠ ssa_sym.sym.NONE → RegHolds y.2.1 c.val ws.val[i].val.val)
    ?_ ?_ _ _ ⟨hs, fun i _ h0 => absurd h0 (by simp)⟩ h
  · rintro ⟨ar1, st1, ok1, j⟩ ⟨ar1', st1', ok1', j'⟩ ⟨srt, I⟩ step
    dsimp only at srt I ⊢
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
          obtain ⟨st2, hrs, hst⟩ := (bind_eq_ok _ _ _).mp hst
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨srt2, -, iff2⟩ := reg_set_spec srt hrs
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
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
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
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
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
  · rintro ⟨ar1, st1, ok1, j⟩ ⟨ar1', st1', ok1'⟩ ⟨srt, I⟩ step hok
    dsimp only at srt I hok ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨st4, ok4⟩, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · rename_i hok0
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact absurd hok hok0
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      intro i hi c hic hin
      have hge' : ¬ j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hge
      exact I i hi (by omega) c hic hin

end BeamcProofs.CertCheck.BarResHeld
