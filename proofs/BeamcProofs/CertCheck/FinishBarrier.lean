import BeamcProofs.CertCheck.WalkGcStep

/-!
# `finish_barrier`, the checker's half of a barrier (P1, 12-17)

`finish_barrier ar s st step results terms cur` closes the walk's `Barrier` step: it binds the
step's written locations to the paired results (or fresh nodes), runs `barrier_gc_step` (a
collecting barrier is `gc_boundary` over the unwritten registers; any other barrier must have no
roots), starts a new epoch whose memory is the carried words, forgets the flags, records the
barrier's term facts and writes the registers.

This file states what an accepted `finish_barrier` is (`FinishOut`, `finish_barrier_spec`), loop by
loop. The walk's invariant across it (P1, non-collecting 12-18 08:00, collecting 12-18 16:00) uses
this file; nothing imports it yet.

Named premise of `finish_barrier_spec`: `sorted` (the register table after `barrier_gc_step` is
sorted). For a non-collecting barrier `barrier_gc_step` returns the state unchanged; for a
collecting one it is a property of `gc_boundary`'s output. Owner P1, with the barrier walk.
-/

namespace BeamcProofs.CertCheck.FinishBarrier

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.RegFile
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.ApplyGc (FreshGrow)

/-! ## Loop 1: the barrier's term facts are appended -/

theorem loop1_spec {v : alloc.vec.Vec U32} {terms : Slice U32} {t : Usize}
    {out : alloc.vec.Vec U32} (ht : t.val ≤ terms.val.length)
    (h : certcheck_mach.finish_barrier_loop1 v terms t = ok out) :
    out.val = v.val ++ terms.val.drop t.val := by
  unfold certcheck_mach.finish_barrier_loop1 at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec U32 × Usize) => certcheck_mach.finish_barrier_loop1.body terms x.1 x.2)
    (fun x => x.2.val ≤ terms.val.length ∧ x.1.val ++ terms.val.drop x.2.val = v.val ++ terms.val.drop t.val)
    (fun y => y.val = v.val ++ terms.val.drop t.val)
    (by
      rintro ⟨v1, t1⟩ ⟨v2, t2⟩ ⟨hl, hi⟩ step
      dsimp only at hl hi ⊢
      unfold certcheck_mach.finish_barrier_loop1.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v3, hv3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨t3, ht3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        try dsimp only
        obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
        have e3 := BeamcProofs.Ssa.add1_ok _ _ ht3
        have hlt' : t1.val < terms.val.length := by simpa [Slice.len] using hlt
        refine ⟨by omega, ?_⟩
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv3, e3, ← hi, List.drop_eq_getElem_cons hxl]
        simp
      · have e := Result.ok_injective step
        simp at e)
    (by
      rintro ⟨v1, t1⟩ y ⟨hl, hi⟩ step
      dsimp only at hl hi ⊢
      unfold certcheck_mach.finish_barrier_loop1.body at step
      dsimp only at step
      split at step
      · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v3, hv3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨t3, ht3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        have : t1.val = terms.val.length := by
          have : ¬ t1.val < terms.val.length := by simpa [Slice.len] using hge
          omega
        rw [← hi, this, List.drop_length, List.append_nil])
  exact post _ _ ⟨ht, rfl⟩ h

/-- With `t = 0`: the result is `v ++ terms`. -/
theorem loop1_zero {v : alloc.vec.Vec U32} {terms : Slice U32} {out : alloc.vec.Vec U32}
    (h : certcheck_mach.finish_barrier_loop1 v terms 0#usize = ok out) :
    out.val = v.val ++ terms.val := by
  have := loop1_spec (by simp) h
  simpa using this

/-! ## Loop 2: the barrier's writes -/

/-- A register `r` (as a number) is written by entry `j` of `ws`. -/
def WritesReg (ws : List SegWrite) (j r : Nat) : Prop :=
  ∃ (h : j < ws.length) (r' : U32), ws[j].loc = .Reg r' ∧ r'.val = r

/-- **What the write loop did** from `(ar0, st0)` over the first `j` writes: the arena grew by
fresh nodes only, only the register table changed (and it stays sorted; a memory write is in the memory
facts already, `barrier_mem`), and every register holds what it held before (when no write so far named it) or
the node of a write that named it: that write's value, or (a `NONE` value) a node at or above the
old arena's length. -/
def WritesInv (ws : List SegWrite) (ar0 : Arena) (st0 : MState)
    (ar1 : Arena) (st1 : MState) (j : Nat) : Prop :=
  BeamcProofs.CertCheck.ApplyGc.FreshGrow ar0 ar1 ∧ st1 = { st0 with regs := st1.regs } ∧
    Sorted st1.regs.val ∧ j ≤ ws.length ∧
    ∀ r y, RegHolds st1 r y →
      (RegHolds st0 r y ∧ ∀ j' < j, ¬ WritesReg ws j' r) ∨
      ∃ j' < j, ∃ (hj : j' < ws.length), WritesReg ws j' r ∧
        ((ws[j'].val ≠ ssa_sym.sym.NONE ∧ y = ws[j'].val.val) ∨
          (ws[j'].val = ssa_sym.sym.NONE ∧ (ar0.nodes.val.length ≤ y ∨ ar1.overflow = true)))

theorem FreshGrow.trans' {a b c : Arena} (h1 : FreshGrow a b) (h2 : FreshGrow b c) : FreshGrow a c := by
  obtain ⟨p1, o1, n1⟩ := h1
  obtain ⟨p2, o2, n2⟩ := h2
  refine ⟨p1.trans p2, fun h => o2 (o1 h), fun hno k hk nd hnd => ?_⟩
  have hno' : b.overflow = false := by
    cases hb : b.overflow
    · rfl
    · rw [o2 hb] at hno; cases hno
  by_cases hkb : k < b.nodes.val.length
  · obtain ⟨t, ht⟩ := p2
    rw [← ht, List.getElem?_append_left hkb] at hnd
    exact n1 hno' k hk nd hnd
  · exact n2 hno k (by omega) nd hnd

theorem loop2_spec {ws : alloc.vec.Vec SegWrite} {ar0 ar2 : Arena} {st0 st3 : MState}
    (hf : st0.flags = ssa_sym.sym.NONE) (hs : Sorted st0.regs.val)
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws true 0#usize = ok (ar2, st3)) :
    WritesInv ws.val ar0 st0 ar2 st3 ws.val.length := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws true x.1 x.2.1 x.2.2)
    (fun x => WritesInv ws.val ar0 st0 x.1 x.2.1 x.2.2.val)
    (fun y => WritesInv ws.val ar0 st0 y.1 y.2 ws.val.length)
    ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, st1, j⟩ ⟨ar1', st1', j'⟩ I step
    dsimp only at I ⊢
    obtain ⟨fg, est, srt, hjl, regs⟩ := I
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      have hlt' : j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hlt
      split at step
      · rename_i hok
        obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw
        obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨st4, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        try dsimp only
        have ej := BeamcProofs.Ssa.add1_ok _ _ hj4
        -- the value node: the write's own, or a fresh one
        have hval : FreshGrow ar1 ar3 ∧
            ((ws.val[j.val].val ≠ ssa_sym.sym.NONE ∧ v = ws.val[j.val].val) ∨
              (ws.val[j.val].val = ssa_sym.sym.NONE ∧
                (ar1.nodes.val.length ≤ v.val ∨ ar3.overflow = true))) := by
          split at hv
          · rename_i hn
            obtain ⟨⟨v1, ar5⟩, hfr, hv⟩ := (bind_eq_ok _ _ _).mp hv
            have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨fpre, fov, fid⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hfr
            refine ⟨⟨fpre, fov, fun hno k hk nd hnd => ?_⟩, ?_⟩
            · obtain ⟨-, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hfr hno
              rw [hnodes] at hnd
              have hkl := (List.getElem?_eq_some_iff.mp hnd).1
              simp only [List.length_append, List.length_singleton] at hkl
              have hk' : k = ar1.nodes.val.length := by omega
              subst hk'
              simp at hnd
              exact ⟨_, hnd.symm⟩
            · right
              refine ⟨hn, ?_⟩
              rw [or_iff_not_imp_right]
              intro ho
              rw [fid (by simpa using ho)]
          · rename_i hn
            have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨⟨List.prefix_refl _, id, fun _ k hk nd hnd => by
              have := (List.getElem?_eq_some_iff.mp hnd).1; omega⟩, .inl ⟨hn, rfl⟩⟩
        have fg3 : FreshGrow ar0 ar3 := FreshGrow.trans' fg hval.1
        have ov3 : ar1.overflow = true → ar3.overflow = true := hval.1.2.1
        -- the old registers' facts, one write further
        have oldR : ∀ r' y, RegHolds st1 r' y → (∀ (hj : j.val < ws.val.length), ¬ WritesReg ws.val j.val r') →
            (RegHolds st0 r' y ∧ ∀ j'' < j4.val, ¬ WritesReg ws.val j'' r') ∨
            ∃ j'' < j4.val, ∃ (hj : j'' < ws.val.length), WritesReg ws.val j'' r' ∧
              ((ws.val[j''].val ≠ ssa_sym.sym.NONE ∧ y = ws.val[j''].val.val) ∨
                (ws.val[j''].val = ssa_sym.sym.NONE ∧
                  (ar0.nodes.val.length ≤ y ∨ ar3.overflow = true))) := by
          intro r' y hr hnw
          rcases regs r' y hr with ⟨h0, hn⟩ | ⟨j'', hj'', hjl'', hw, hv''⟩
          · refine .inl ⟨h0, fun j'' hj'' => ?_⟩
            rw [ej] at hj''
            rcases Nat.lt_or_ge j'' j.val with hlt2 | hge2
            · exact hn j'' hlt2
            · have : j'' = j.val := by omega
              subst this; exact hnw hlt'
          · refine .inr ⟨j'', by omega, hjl'', hw, ?_⟩
            rcases hv'' with h1 | ⟨h2, h3 | h4⟩
            · exact .inl h1
            · exact .inr ⟨h2, .inl h3⟩
            · exact .inr ⟨h2, .inr (ov3 h4)⟩
        cases hloc : ws.val[j.val].loc with
        | Reg r =>
          rw [hloc] at hst
          dsimp only at hst
          obtain ⟨srt2, est2, iff2⟩ := reg_set_spec srt hst
          refine ⟨fg3, ?_, srt2, by omega, fun r' y hr => ?_⟩
          · rw [est2, est]
          · rcases (iff2 r' y).mp hr with ⟨hr1, hy⟩ | ⟨hne, hr1⟩
            · refine .inr ⟨j.val, by omega, hlt', ⟨hlt', r, hloc, hr1.symm⟩, ?_⟩
              rcases hval.2 with ⟨hn, hv⟩ | ⟨hn, hb | ho⟩
              · exact .inl ⟨hn, by rw [hy, hv]⟩
              · exact .inr ⟨hn, .inl (by rw [hy]; exact le_trans (List.IsPrefix.length_le fg.1) hb)⟩
              · exact .inr ⟨hn, .inr ho⟩
            · exact oldR r' y hr1 (fun hj ⟨_, r'', hl, hr''⟩ => by
                rw [hloc] at hl; cases hl; exact hne hr''.symm)
        | Mem a wd =>
          rw [hloc] at hst
          dsimp only at hst
          cases Result.ok_injective hst
          refine ⟨fg3, est, srt, by omega, fun r' y hr => ?_⟩
          exact oldR r' y hr (fun hj ⟨_, r'', hl, _⟩ => by rw [hloc] at hl; cases hl)
        | Flags =>
          rw [hloc] at hst
          dsimp only at hst
          cases Result.ok_injective hst
          refine ⟨fg3, ?_, srt, by omega, fun r' y hr => ?_⟩
          · rw [est]; simp [hf]
          · exact oldR r' y hr (fun hj ⟨_, r'', hl, _⟩ => by rw [hloc] at hl; cases hl)
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ar1, st1, j⟩ ⟨ar1', st1'⟩ I step
    dsimp only at I ⊢
    obtain ⟨fg, est, srt, hjl, regs⟩ := I
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · split at step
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
      try dsimp only
      have : j.val = ws.val.length := by
        have : ¬ j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega
      rw [← this]
      exact ⟨fg, est, srt, hjl, regs⟩
  · dsimp only
    refine ⟨⟨List.prefix_refl _, id, fun _ k hk nd hnd => by
      have := (List.getElem?_eq_some_iff.mp hnd).1; omega⟩, by cases st0; rfl, hs, by simp,
      fun r y hr => .inl ⟨hr, fun j' hj => by simp at hj⟩⟩


/-! ## Loop 0: the writes with the results bound -/

def BindInv (stp : opt_verify.seg.SymStep) (results : Slice U32) (ws : List SegWrite) (k i : Nat) :
    Prop :=
  ws.length = i ∧ i ≤ stp.writes.val.length ∧ k ≤ results.val.length ∧
    ∀ j (hj : j < ws.length) (hj' : j < stp.writes.val.length),
      ws[j].loc = stp.writes.val[j].loc ∧
      (stp.writes.val[j].val = ssa_sym.sym.NONE → ws[j].val = ssa_sym.sym.NONE) ∧
      (ws[j].val ≠ ssa_sym.sym.NONE → ws[j].val ∈ results.val) ∧
      (stp.writes.val[j].val ≠ ssa_sym.sym.NONE → ws[j].val ∈ results.val)

theorem loc_clone (l : opt_verify.seg.Loc) : opt_verify.seg.Loc.Insts.CoreCloneClone.clone l = ok l := by
  cases l <;>
    simp [opt_verify.seg.Loc.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      core.clone.impls.CloneU8.clone, lift] <;> rfl

theorem loop0_spec {results : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {k : Usize}
    (h : certcheck_mach.finish_barrier_loop0 results stp.writes (alloc.vec.Vec.new _) 0#usize 0#usize true =
      ok (ws, k, true)) :
    BindInv stp results ws.val k.val stp.writes.val.length := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec SegWrite × Usize × Usize × Bool) =>
      certcheck_mach.finish_barrier_loop0.body results stp.writes x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => x.2.2.2 = true → BindInv stp results x.1.val x.2.1.val x.2.2.1.val)
    (fun (y : alloc.vec.Vec SegWrite × Usize × Bool) => y.2.2 = true →
      BindInv stp results y.1.val y.2.1.val stp.writes.val.length)
    ?_ ?_ _ _ ?_ h rfl
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, i2, ok2⟩ I step hok2
    dsimp only at I hok2 ⊢
    unfold certcheck_mach.finish_barrier_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · rename_i hok1
        obtain ⟨len, li, hlk, all⟩ := I hok1
        obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw
        obtain ⟨⟨ws3, k3, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        try dsimp only at hok2 ⊢
        have ei := BeamcProofs.Ssa.add1_ok _ _ hi3
        -- the new entry: the step's location, its own `NONE` or the next result
        have key : ∃ x, ws3.val = ws1.val ++ [{ loc := stp.writes.val[i1.val].loc, val := x }] ∧
            (stp.writes.val[i1.val].val = ssa_sym.sym.NONE → x = ssa_sym.sym.NONE) ∧
            (x ≠ ssa_sym.sym.NONE → x ∈ results.val) ∧
            (stp.writes.val[i1.val].val ≠ ssa_sym.sym.NONE → x ∈ results.val) ∧ k3.val ≤ results.val.length ∧ ok3 = true := by
          split at hb
          · rename_i hn
            obtain ⟨l, hl, hb⟩ := (bind_eq_ok _ _ _).mp hb
            rw [loc_clone] at hl
            cases Result.ok_injective hl
            obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            exact ⟨_, BeamcProofs.Ssa.push_ok _ _ _ hws4, fun _ => rfl, fun h => absurd rfl h, fun h => absurd hn h, hlk, hok1⟩
          · rename_i hn
            split at hb
            · rename_i hkl
              obtain ⟨l, hl, hb⟩ := (bind_eq_ok _ _ _).mp hb
              rw [loc_clone] at hl
              cases Result.ok_injective hl
              obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨k4, hk4, hb⟩ := (bind_eq_ok _ _ _).mp hb
              have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
              have ek := BeamcProofs.Ssa.add1_ok _ _ hk4
              have hkl' : k1.val < results.val.length := by simpa [Slice.len] using hkl
              exact ⟨_, BeamcProofs.Ssa.push_ok _ _ _ hws4, fun h => absurd h hn,
                fun _ => List.getElem_mem _, fun _ => List.getElem_mem _, by omega, hok1⟩
            · have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, -, rfl⟩ := e
              simp at hok2
        obtain ⟨x, hws3, hn, hr, hr', hk3, rfl⟩ := key
        refine ⟨by rw [hws3, List.length_append, len, ei]; rfl, by omega, hk3, fun j hj hj' => ?_⟩
        have hj2 : j < (ws1.val ++ [({ loc := stp.writes.val[i1.val].loc, val := x } : SegWrite)]).length :=
          hws3 ▸ hj
        rw [List.getElem_of_eq hws3 hj]
        by_cases hjl : j < ws1.val.length
        · rw [List.getElem_append_left hjl]
          exact all j hjl hj'
        · have : j = ws1.val.length := by simp at hj2; omega
          subst this
          rw [List.getElem_append_right (by omega)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          have e2 : stp.writes.val[ws1.val.length] = stp.writes.val[i1.val] := by simp only [len]
          rw [e2]
          exact ⟨rfl, hn, hr, hr'⟩
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ws1, k1, i1, ok1⟩ ⟨ws2, k2, ok2⟩ I step hok2
    dsimp only at I hok2 ⊢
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
        obtain ⟨-, -, rfl⟩ := e
        simp_all
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨len, li, hlk, all⟩ := I hok2
      have : i1.val = stp.writes.val.length := by
        have : ¬ i1.val < stp.writes.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega
      exact ⟨len.trans this, by omega, hlk, all⟩
  · intro _; exact ⟨by simp, by simp, by simp, fun j hj => by simp at hj⟩

/-! ## The barrier's memory writes (`barrier_mem`) -/

/-- The memory facts of the memory writes in `ws`, in order. -/
def memWrites (ws : List SegWrite) : List (U32 × U8 × U32) :=
  ws.filterMap fun w => match w.loc with
    | .Mem a wd => some (a, wd, w.val)
    | _ => none

theorem mem_memWrites {ws : List SegWrite} {e : U32 × U8 × U32} :
    e ∈ memWrites ws ↔ ∃ j, ∃ (hj : j < ws.length), ws[j].loc = .Mem e.1 e.2.1 ∧ ws[j].val = e.2.2 := by
  unfold memWrites
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    refine ⟨j, hj, ?_⟩
    cases hl : ws[j].loc with
    | Mem a wd => rw [hl] at he; cases he; exact ⟨rfl, rfl⟩
    | Reg r => rw [hl] at he; cases he
    | Flags => rw [hl] at he; cases he
  · rintro ⟨j, hj, hl, hv⟩
    exact ⟨ws[j], List.getElem_mem hj, by rw [hl]; simp only [hv]⟩

theorem memWrites_append (a b : List SegWrite) : memWrites (a ++ b) = memWrites a ++ memWrites b := by
  unfold memWrites; exact List.filterMap_append

/-- **`barrier_mem`**: the carried facts, then the memory writes'. -/
theorem barrierMem_spec {c m : alloc.vec.Vec (U32 × U8 × U32)} {ws : Slice SegWrite}
    (h : certcheck_mach.barrier_mem c ws = ok m) : m.val = c.val ++ memWrites ws.val := by
  unfold certcheck_mach.barrier_mem certcheck_mach.barrier_mem_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (U32 × U8 × U32) × Usize) => certcheck_mach.barrier_mem_loop.body ws x.1 x.2)
    (fun x => x.2.val ≤ ws.val.length ∧ x.1.val = c.val ++ memWrites (ws.val.take x.2.val))
    (fun y => y.val = c.val ++ memWrites ws.val) ?_ ?_ (c, 0#usize) m ⟨by simp, by simp [memWrites]⟩ h
  · rintro ⟨o, i⟩ ⟨o', i'⟩ ⟨hi, I⟩ step
    dsimp only at hi I ⊢
    unfold certcheck_mach.barrier_mem_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
      obtain ⟨o2, ho2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have ei := BeamcProofs.Ssa.add1_ok _ _ hi2
      refine ⟨by omega, ?_⟩
      have ht : ws.val.take i2.val = ws.val.take i.val ++ [ws.val[i.val]] := by
        rw [ei, List.take_succ_eq_append_getElem hwl]
      rw [ht, memWrites_append, ← List.append_assoc, ← I]
      cases hl : ws.val[i.val].loc with
      | Mem a wd =>
        rw [hl] at ho2
        rw [BeamcProofs.Ssa.push_ok _ _ _ ho2]
        simp [memWrites, hl]
      | Reg r =>
        rw [hl] at ho2
        cases Result.ok_injective ho2
        simp [memWrites, hl]
      | Flags =>
        rw [hl] at ho2
        cases Result.ok_injective ho2
        simp [memWrites, hl]
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨o, i⟩ y ⟨hi, I⟩ step
    dsimp only at hi I ⊢
    unfold certcheck_mach.barrier_mem_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o2, ho2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp at e
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hge' : ¬ i.val < ws.val.length := by simpa [Slice.len] using hge
      rw [I, List.take_of_length_le (by omega)]

/-! ## The whole step -/

/-- **What an accepted `finish_barrier` is.** The step at `step` is a barrier; `ws` its writes
with every non-`NONE` value one of the results (`loop0`; which write gets which result is not
stated); `barrier_gc_step` (a collecting barrier's
`gc_boundary`, or, with no roots, nothing) accepted with carried words `c` at `(ar1, st1)`; then
the new epoch with memory `c` and the step's memory writes (`memWrites`), no flags, the term facts
appended, the writes (`WritesInv` from the new epoch's state) and the epoch's register snapshot. -/
def FinishOut (s : opt_verify.seg.Segment) (ar : Arena) (st : MState) (step : U32)
    (results terms : Slice U32) (ar' : Arena) (st' : MState) : Prop :=
  ∃ (stp : opt_verify.seg.SymStep) (ws : alloc.vec.Vec SegWrite) (c : alloc.vec.Vec (U32 × U8 × U32))
    (ar1 : Arena) (st1 : MState) (st2 : MState) (v : alloc.vec.Vec U32) (st3 : MState),
    s.steps.val[step.val]? = some stp ∧
    certcheck_mach.barrier_gc_step ar st stp.kind (alloc.vec.Vec.deref ws) = ok (some c, ar1, st1) ∧
    certcheck_mach.new_epoch st1 = ok st2 ∧
    v.val = st2.terms.val ++ terms.val ∧
    WritesInv ws.val ar1
      { st2 with flags := ssa_sym.sym.NONE, mem := st3.mem, terms := v, mem_facts := alloc.vec.Vec.len st3.mem }
      ar' st3 ws.val.length ∧
    (∃ v1 : alloc.vec.Vec (U32 × U32), v1.val = st3.regs.val ∧ st' = { st3 with epoch_regs := v1 }) ∧
    -- the writes are the step's locations; a non-`NONE` value is one of the results
    ws.val.length = stp.writes.val.length ∧
    (∀ j (hj : j < ws.val.length) (hj' : j < stp.writes.val.length),
      ws.val[j].loc = stp.writes.val[j].loc ∧
      (stp.writes.val[j].val = ssa_sym.sym.NONE → ws.val[j].val = ssa_sym.sym.NONE) ∧
      (ws.val[j].val ≠ ssa_sym.sym.NONE → ws.val[j].val ∈ results.val)) ∧
    st3.mem.val = c.val ++ memWrites ws.val

theorem new_epoch_eq {st st2 : MState} (h : certcheck_mach.new_epoch st = ok st2) :
    ∃ (i : U32) (v : alloc.vec.Vec (U32 × U32)), st.epoch + 1#u32 = ok i ∧ v.val = st.regs.val ∧
      st2 = { st with
        mem := alloc.vec.Vec.new _, epoch := i, epoch_regs := v,
        heap0 := ssa_sym.sym.NONE, room := 0#i64, mem_facts := 0#usize,
        ctx_rem_bounds := alloc.vec.Vec.new _ } := by
  unfold certcheck_mach.new_epoch at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  exact ⟨i, v, hi, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv, (Result.ok_injective h).symm⟩

set_option maxHeartbeats 3000000 in
/-- **An accepted `finish_barrier`** (`FinishOut`). -/
theorem finish_barrier_spec {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val) :
    FinishOut s ar st step results terms ar' st' := by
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
        obtain ⟨cm, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st3⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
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
          flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm }) rfl (by rw [est2]; exact srt1) h2
        obtain rfl : st3.mem = cm := congrArg certcheck_mach.MState.mem w.2.1
        refine ⟨stp, ws, c, ar1, st1, st2, v, st3, ?_, hg, hst2, loop1_zero hv, w,
          ⟨v1, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv1, rfl⟩, len, fun j hj hj' => ⟨(all j hj hj').1, (all j hj hj').2.1, (all j hj hj').2.2.1⟩,
          by have := barrierMem_spec hcm; simpa only [BeamcProofs.Ssa.deref_val] using this⟩
        exact hidx
    · have e := Result.ok_injective h
      simp at e
  · have e := Result.ok_injective h
    simp at e

end BeamcProofs.CertCheck.FinishBarrier
