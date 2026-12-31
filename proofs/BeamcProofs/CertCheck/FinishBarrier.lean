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
    (∃ Tnk, (∀ x ∈ Tnk.val, x ∈ st1.terms.val ∨ (∃ e ∈ st1.regs.val, e.2 = x) ∨ (∃ c ∈ st1.mem.val, c.2.2 = x)) ∧
      certcheck_mach.new_epoch { st1 with terms := Tnk } = ok st2) ∧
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

private theorem has_tag_false {xs : Slice (U32 × U64)} {w : U32}
    (h : certcheck_mach.has_tag xs w = ok false) : ∀ e ∈ xs.val, e.1 ≠ w := by
  unfold certcheck_mach.has_tag certcheck_mach.has_tag_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : Usize × Bool => ∃ hlen : s.1.val ≤ xs.val.length,
      (s.2 = false → ∀ j (hj : j < s.1.val), (xs.val[j]'(Nat.lt_of_lt_of_le hj hlen)).1 ≠ w))
    (fun r => r = false → ∀ e ∈ xs.val, e.1 ≠ w)
    ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩ h rfl
  · rintro ⟨i, found⟩ y' ⟨hlen, hpre⟩ step
    unfold certcheck_mach.has_tag_loop.body at step; dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · cases Result.ok_injective step
      · rename_i hnf
        have hf : found = false := by cases found with | false => rfl | true => exact absurd rfl hnf
        obtain ⟨⟨i2, _⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step; cases e
        have hlt' : i.val < xs.val.length := by simpa using hlt
        have hi3v : i3.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi3] at this; simp at this; omega
        dsimp only at hlen hpre ⊢
        refine ⟨by omega, fun hnf' j hj => ?_⟩
        have hne : i2 ≠ w := by intro heq; subst heq; simp at hnf'
        by_cases hji : j < i.val
        · exact hpre hf j hji
        · have hjEq : j = i.val := by omega
          subst hjEq
          obtain ⟨_, hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
          rw [← hget]; exact hne
    · cases Result.ok_injective step
  · rintro ⟨i, found⟩ r ⟨hlen, hpre⟩ step
    unfold certcheck_mach.has_tag_loop.body at step; dsimp only at step
    split at step
    · split at step
      · cases found
        · simp_all
        · have := Result.ok_injective step; cases this; intro hf; cases hf
      · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step; cases e
      intro hf e hmem
      dsimp only at hlen hpre
      have hiEq : i.val = xs.val.length := by
        have : ¬ i.val < xs.val.length := by simpa using hge
        omega
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hpre hf j (by omega)

private theorem has_size_false {xs : Slice (U32 × I64)} {w : U32}
    (h : certcheck_mach.has_size xs w = ok false) : ∀ e ∈ xs.val, e.1 ≠ w := by
  unfold certcheck_mach.has_size certcheck_mach.has_size_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : Usize × Bool => ∃ hlen : s.1.val ≤ xs.val.length,
      (s.2 = false → ∀ j (hj : j < s.1.val), (xs.val[j]'(Nat.lt_of_lt_of_le hj hlen)).1 ≠ w))
    (fun r => r = false → ∀ e ∈ xs.val, e.1 ≠ w)
    ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩ h rfl
  · rintro ⟨i, found⟩ y' ⟨hlen, hpre⟩ step
    unfold certcheck_mach.has_size_loop.body at step; dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · cases Result.ok_injective step
      · rename_i hnf
        have hf : found = false := by cases found with | false => rfl | true => exact absurd rfl hnf
        obtain ⟨⟨i2, _⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step; cases e
        have hlt' : i.val < xs.val.length := by simpa using hlt
        have hi3v : i3.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi3] at this; simp at this; omega
        dsimp only at hlen hpre ⊢
        refine ⟨by omega, fun hnf' j hj => ?_⟩
        have hne : i2 ≠ w := by intro heq; subst heq; simp at hnf'
        by_cases hji : j < i.val
        · exact hpre hf j hji
        · have hjEq : j = i.val := by omega
          subst hjEq
          obtain ⟨_, hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
          rw [← hget]; exact hne
    · cases Result.ok_injective step
  · rintro ⟨i, found⟩ r ⟨hlen, hpre⟩ step
    unfold certcheck_mach.has_size_loop.body at step; dsimp only at step
    split at step
    · split at step
      · cases found
        · simp_all
        · have := Result.ok_injective step; cases this; intro hf; cases hf
      · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step; cases e
      intro hf e hmem
      dsimp only at hlen hpre
      have hiEq : i.val = xs.val.length := by
        have : ¬ i.val < xs.val.length := by simpa using hge
        omega
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hpre hf j (by omega)

theorem fact_of_all_ne {xs : Slice (U32 × U64)} {w : U32} {t : U64}
    (hall : ∀ e ∈ xs.val, e.1 ≠ w) (h : certcheck_mach.fact_of xs w = ok t) :
    t = core.num.U64.MAX := by
  unfold certcheck_mach.fact_of certcheck_mach.fact_of_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : Usize × U64 => s.2 = core.num.U64.MAX)
    (fun r => r = core.num.U64.MAX)
    ?_ ?_ _ _ rfl h
  · rintro ⟨i, cur⟩ y' hcur step
    unfold certcheck_mach.fact_of_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨i2, v2⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out1, hout1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; cases e
      obtain ⟨hi', hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
      have hne : i2 ≠ w := hall (i2, v2) (by rw [hget]; exact List.getElem_mem hi')
      rw [if_neg hne] at hout1
      have eo := Result.ok_injective hout1; rw [← eo]; exact hcur
    · cases Result.ok_injective step
  · rintro ⟨i, cur⟩ r hcur step
    unfold certcheck_mach.fact_of_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step; cases e; exact hcur

theorem size_of_obj_all_ne {xs : Slice (U32 × I64)} {w : U32} {s : I64}
    (hall : ∀ e ∈ xs.val, e.1 ≠ w) (h : certcheck_mach.size_of_obj xs w = ok s) :
    s = 1#i64 := by
  unfold certcheck_mach.size_of_obj certcheck_mach.size_of_obj_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : Usize × I64 => s.2 = 1#i64)
    (fun r => r = 1#i64)
    ?_ ?_ _ _ rfl h
  · rintro ⟨i, cur⟩ y' hcur step
    unfold certcheck_mach.size_of_obj_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨i2, v2⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out1, hout1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; cases e
      obtain ⟨hi', hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
      have hne : i2 ≠ w := hall (i2, v2) (by rw [hget]; exact List.getElem_mem hi')
      rw [if_neg hne] at hout1
      have eo := Result.ok_injective hout1; rw [← eo]; exact hcur
    · cases Result.ok_injective step
  · rintro ⟨i, cur⟩ r hcur step
    unfold certcheck_mach.size_of_obj_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step; cases e; exact hcur

theorem known_terms_mem_full {ar : Arena} {st : MState}
    {known : alloc.vec.Vec (U32 × U64 × I64)}
    (h : certcheck_mach.known_terms ar st = ok known) :
    ∀ p ∈ known.val,
      ((∃ e ∈ st.regs.val, e.2 = p.1) ∨ (∃ c ∈ st.mem.val, c.2.2 = p.1)) ∧
      (p.1 ∈ st.terms.val ∨
        ((∀ e ∈ st.tags.val, e.1 ≠ p.1) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ p.1))) ∧
      certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) p.1 = ok p.2.1 ∧
      certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) p.1 = ok p.2.2 := by
  have rkw_mem : ∀ {st0 : MState} {out out' : alloc.vec.Vec (U32 × U64 × I64)} {w : U32}
      (hrk : certcheck_mach.record_known_word ar st0 w out = ok out'),
      ∀ p ∈ out'.val, p ∈ out.val ∨ (p.1 = w ∧
        (w ∈ st0.terms.val ∨
          ((∀ e ∈ st0.tags.val, e.1 ≠ w) ∧ (∀ e ∈ st0.sizes.val, e.1 ≠ w))) ∧
        certcheck_mach.fact_of (alloc.vec.Vec.deref st0.tags) w = ok p.2.1 ∧
        certcheck_mach.size_of_obj (alloc.vec.Vec.deref st0.sizes) w = ok p.2.2) := by
    intro st0 out out' w hrk p hp
    unfold certcheck_mach.record_known_word at hrk
    split at hrk
    · obtain ⟨n, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
      obtain ⟨b, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
      split at hrk
      · obtain ⟨b1, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
        split at hrk
        · obtain ⟨b2, hb2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          split at hrk
          · -- w ∈ st0.terms.val
            rename_i hb2t
            have hb2' : b2 = true := by simpa using hb2t
            subst hb2'
            obtain ⟨b3, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            split at hrk
            · have e := Result.ok_injective hrk; cases e; exact .inl hp
            · obtain ⟨tg, htg, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              obtain ⟨sz, hsz, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              rw [BeamcProofs.Ssa.push_ok _ _ _ hrk] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact .inl hp
              · rw [List.mem_singleton] at hp; subst hp
                have hwm : w ∈ st0.terms.val := by
                  simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem hb2
                exact .inr ⟨rfl, .inl hwm, htg, hsz⟩
          · -- !has_tag && !has_size
            obtain ⟨b3, hb3, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            split at hrk
            · have e := Result.ok_injective hrk; cases e; exact .inl hp
            · rename_i hnt
              have hb3f : b3 = false := by cases b3 with | false => rfl | true => exact absurd rfl hnt
              subst hb3f
              obtain ⟨b4, hb4, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              split at hrk
              · have e := Result.ok_injective hrk; cases e; exact .inl hp
              · rename_i hns
                have hb4f : b4 = false := by cases b4 with | false => rfl | true => exact absurd rfl hns
                subst hb4f
                obtain ⟨b5, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                split at hrk
                · have e := Result.ok_injective hrk; cases e; exact .inl hp
                · obtain ⟨tg, htg, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                  obtain ⟨sz, hsz, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                  rw [BeamcProofs.Ssa.push_ok _ _ _ hrk] at hp
                  rcases List.mem_append.mp hp with hp | hp
                  · exact .inl hp
                  · rw [List.mem_singleton] at hp; subst hp
                    refine .inr ⟨rfl, .inr ⟨?_, ?_⟩, htg, hsz⟩
                    · simpa [BeamcProofs.Ssa.deref_val] using has_tag_false hb3
                    · simpa [BeamcProofs.Ssa.deref_val] using has_size_false hb4
        · have e := Result.ok_injective hrk; cases e; exact .inl hp
      · have e := Result.ok_injective hrk; cases e; exact .inl hp
    · have e := Result.ok_injective hrk; cases e; exact .inl hp
  unfold certcheck_mach.known_terms at h
  obtain ⟨⟨v, i, v1, i1, v2, i2, i3, v3, v4, v5, v6, v7, i4, i5, i6, v8, i7, v9, v10, v11, v12, out1⟩, h0, h1⟩ :=
    (bind_eq_ok _ _ _).mp h
  have hmem0 : v1 = st.mem ∧ v3 = st.terms ∧ v6 = st.tags ∧ v7 = st.sizes ∧ ∀ p ∈ out1.val,
      (∃ e ∈ st.regs.val, e.2 = p.1) ∧
      (p.1 ∈ st.terms.val ∨
        ((∀ e ∈ st.tags.val, e.1 ≠ p.1) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ p.1))) ∧
      certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) p.1 = ok p.2.1 ∧
      certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) p.1 = ok p.2.2 := by
    unfold certcheck_mach.known_terms_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s : alloc.vec.Vec (U32 × U64 × I64) × Usize => ∀ p ∈ s.1.val,
        (∃ e ∈ st.regs.val, e.2 = p.1) ∧
        (p.1 ∈ st.terms.val ∨
          ((∀ e ∈ st.tags.val, e.1 ≠ p.1) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ p.1))) ∧
        certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) p.1 = ok p.2.1 ∧
        certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) p.1 = ok p.2.2)
      (fun r => r.2.2.1 = st.mem ∧ r.2.2.2.2.2.2.2.1 = st.terms ∧
        r.2.2.2.2.2.2.2.2.2.2.1 = st.tags ∧ r.2.2.2.2.2.2.2.2.2.2.2.1 = st.sizes ∧
        ∀ p ∈ r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val,
        (∃ e ∈ st.regs.val, e.2 = p.1) ∧
        (p.1 ∈ st.terms.val ∨
          ((∀ e ∈ st.tags.val, e.1 ≠ p.1) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ p.1))) ∧
        certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) p.1 = ok p.2.1 ∧
        certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) p.1 = ok p.2.2)
      ?_ ?_ _ _ (fun _ hp => by simp [alloc.vec.Vec.new] at hp) h0
    · rintro ⟨out, j⟩ y' hP step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hre : (r, w) ∈ st.regs.val := by rw [← hv.symm]; exact List.getElem_mem hl
        obtain ⟨out', hrk, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step; cases e
        intro p hp
        rcases rkw_mem hrk p hp with hp | ⟨hp1, htag, hft, hsz⟩
        · exact hP p hp
        · exact ⟨⟨(r, w), hre, hp1.symm⟩, hp1 ▸ htag, hp1 ▸ hft, hp1 ▸ hsz⟩
      · cases Result.ok_injective step
    · rintro ⟨out, j⟩ y' hP step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step; cases e; exact ⟨rfl, rfl, rfl, rfl, hP⟩
  have hst_m : st.mem = v1 := hmem0.1.symm
  have hst_t : st.terms = v3 := hmem0.2.1.symm
  have hst_g : st.tags = v6 := hmem0.2.2.1.symm
  have hst_z : st.sizes = v7 := hmem0.2.2.2.1.symm
  have hmem0_out := hmem0.2.2.2.2
  unfold certcheck_mach.known_terms_loop1 at h1
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : alloc.vec.Vec (U32 × U64 × I64) × Usize =>
      ∀ p ∈ s.1.val,
        ((∃ e ∈ st.regs.val, e.2 = p.1) ∨ (∃ c ∈ st.mem.val, c.2.2 = p.1)) ∧
        (p.1 ∈ st.terms.val ∨
          ((∀ e ∈ st.tags.val, e.1 ≠ p.1) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ p.1))) ∧
        certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) p.1 = ok p.2.1 ∧
        certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) p.1 = ok p.2.2)
    (fun r : alloc.vec.Vec (U32 × U64 × I64) =>
      ∀ p ∈ r.val,
        ((∃ e ∈ st.regs.val, e.2 = p.1) ∨ (∃ c ∈ st.mem.val, c.2.2 = p.1)) ∧
        (p.1 ∈ st.terms.val ∨
          ((∀ e ∈ st.tags.val, e.1 ≠ p.1) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ p.1))) ∧
        certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) p.1 = ok p.2.1 ∧
        certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) p.1 = ok p.2.2)
    ?_ ?_ _ _ (fun p hp => ⟨.inl (hmem0_out p hp).1, (hmem0_out p hp).2⟩) h1
  · rintro ⟨out, j⟩ y' hP step
    unfold certcheck_mach.known_terms_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, wd, w⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
      have hce : (a, wd, w) ∈ st.mem.val := by rw [hst_m, ← hv.symm]; exact List.getElem_mem hl
      obtain ⟨out', hrk, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; cases e
      intro p hp
      rcases rkw_mem hrk p hp with hp | ⟨hp1, htag, hft, hsz⟩
      · exact hP p hp
      · dsimp only at htag hft hsz
        rw [← hst_t, ← hst_g, ← hst_z] at htag
        rw [← hst_g] at hft
        rw [← hst_z] at hsz
        exact ⟨.inr ⟨(a, wd, w), hce, hp1.symm⟩, hp1 ▸ htag, hp1 ▸ hft, hp1 ▸ hsz⟩
    · cases Result.ok_injective step
  · rintro ⟨out, j⟩ y' hP step
    unfold certcheck_mach.known_terms_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, wd, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step; cases e; exact hP

theorem known_terms_is_known {ar : Arena} {st : MState}
    {known : alloc.vec.Vec (U32 × U64 × I64)}
    (h : certcheck_mach.known_terms ar st = ok known) :
    ∀ p ∈ known.val, certcheck_mach.is_known_term ar st p.1 = ok true := by
  have rkw_ik : ∀ {st0 : MState} {out out' : alloc.vec.Vec (U32 × U64 × I64)} {w : U32}
      (hrk : certcheck_mach.record_known_word ar st0 w out = ok out'),
      ∀ p ∈ out'.val, p ∈ out.val ∨
        (p.1 = w ∧ certcheck_mach.is_known_term ar st0 w = ok true) := by
    intro st0 out out' w hrk p hp
    unfold certcheck_mach.record_known_word at hrk
    split at hrk
    · obtain ⟨n, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
      obtain ⟨b, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
      split at hrk
      · obtain ⟨b1, hb1, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
        split at hrk
        · rename_i hb1t
          have hb1' : b1 = true := by simpa using hb1t
          subst hb1'
          obtain ⟨b2, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          split at hrk
          · obtain ⟨b3, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            split at hrk
            · have e := Result.ok_injective hrk; cases e; exact .inl hp
            · obtain ⟨tg, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              obtain ⟨sz, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              rw [BeamcProofs.Ssa.push_ok _ _ _ hrk] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact .inl hp
              · rw [List.mem_singleton] at hp; subst hp
                exact .inr ⟨rfl, hb1⟩
          · obtain ⟨b3, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            split at hrk
            · have e := Result.ok_injective hrk; cases e; exact .inl hp
            · obtain ⟨b4, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              split at hrk
              · have e := Result.ok_injective hrk; cases e; exact .inl hp
              · obtain ⟨b5, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                split at hrk
                · have e := Result.ok_injective hrk; cases e; exact .inl hp
                · obtain ⟨tg, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                  obtain ⟨sz, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                  rw [BeamcProofs.Ssa.push_ok _ _ _ hrk] at hp
                  rcases List.mem_append.mp hp with hp | hp
                  · exact .inl hp
                  · rw [List.mem_singleton] at hp; subst hp
                    exact .inr ⟨rfl, hb1⟩
        · have e := Result.ok_injective hrk; cases e; exact .inl hp
      · have e := Result.ok_injective hrk; cases e; exact .inl hp
    · have e := Result.ok_injective hrk; cases e; exact .inl hp
  unfold certcheck_mach.known_terms at h
  obtain ⟨⟨v, i, v1, i1, v2, i2, i3, v3, v4, v5, v6, v7, i4, i5, i6, v8, i7, v9, v10, v11, v12, out1⟩, h0, h1⟩ :=
    (bind_eq_ok _ _ _).mp h
  have hmem0 : ∀ p ∈ out1.val, certcheck_mach.is_known_term ar st p.1 = ok true := by
    unfold certcheck_mach.known_terms_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s : alloc.vec.Vec (U32 × U64 × I64) × Usize =>
        ∀ p ∈ s.1.val, certcheck_mach.is_known_term ar st p.1 = ok true)
      (fun r => ∀ p ∈ r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val,
        certcheck_mach.is_known_term ar st p.1 = ok true)
      ?_ ?_ _ _ (fun _ hp => by simp [alloc.vec.Vec.new] at hp) h0
    · rintro ⟨out, j⟩ y' hP step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', hrk, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step; cases e
        intro p hp
        rcases rkw_ik hrk p hp with hp | ⟨hp1, hik⟩
        · exact hP p hp
        · exact hp1 ▸ hik
      · cases Result.ok_injective step
    · rintro ⟨out, j⟩ y' hP step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step; cases e; exact hP
  have heq_st : certcheck_mach.MState.mk v i v1 i1 v2 i2 i3 v3 v4 v5 v6 v7 i4 i5 i6 v8 i7 v9 v10 v11 v12 = st := by
    unfold certcheck_mach.known_terms_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => certcheck_mach.MState.mk r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1
        r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st)
      ?_ ?_ _ _ trivial h0
    · rintro ⟨out, j⟩ y' _ step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step; cases e; trivial
      · cases Result.ok_injective step
    · rintro ⟨out, j⟩ y' _ step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step; cases e; rfl
  unfold certcheck_mach.known_terms_loop1 at h1
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : alloc.vec.Vec (U32 × U64 × I64) × Usize =>
      ∀ p ∈ s.1.val, certcheck_mach.is_known_term ar st p.1 = ok true)
    (fun r : alloc.vec.Vec (U32 × U64 × I64) =>
      ∀ p ∈ r.val, certcheck_mach.is_known_term ar st p.1 = ok true)
    ?_ ?_ _ _ hmem0 h1
  · rintro ⟨out, j⟩ y' hP step
    unfold certcheck_mach.known_terms_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, wd, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out', hrk, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; cases e
      intro p hp
      rcases rkw_ik hrk p hp with hp | ⟨hp1, hik⟩
      · exact hP p hp
      · rw [heq_st] at hik; exact hp1 ▸ hik
    · cases Result.ok_injective step
  · rintro ⟨out, j⟩ y' hP step
    unfold certcheck_mach.known_terms_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, wd, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step; cases e; exact hP

private theorem known_terms_mem {ar : Arena} {st : MState}
    {known : alloc.vec.Vec (U32 × U64 × I64)}
    (h : certcheck_mach.known_terms ar st = ok known) :
    ∀ p ∈ known.val, (∃ e ∈ st.regs.val, e.2 = p.1) ∨ (∃ c ∈ st.mem.val, c.2.2 = p.1) :=
  fun p hp => (known_terms_mem_full h p hp).1

theorem known_terms_is_load_or_fresh {ar : Arena} {st : MState}
    {known : alloc.vec.Vec (U32 × U64 × I64)}
    (h : certcheck_mach.known_terms ar st = ok known) :
    ∀ p ∈ known.val,
      (∃ a ep, ar.nodes.val[p.1.val]? = some (.Load a ep)) ∨
      (∃ k, ar.nodes.val[p.1.val]? = some (.Fresh k)) := by
  have rkw_lf : ∀ {st0 : MState} {out out' : alloc.vec.Vec (U32 × U64 × I64)} {w : U32}
      (hrk : certcheck_mach.record_known_word ar st0 w out = ok out'),
      ∀ p ∈ out'.val, p ∈ out.val ∨
        (p.1 = w ∧ ((∃ a ep, ar.nodes.val[w.val]? = some (.Load a ep)) ∨
          (∃ k, ar.nodes.val[w.val]? = some (.Fresh k)))) := by
    intro st0 out out' w hrk p hp
    unfold certcheck_mach.record_known_word at hrk
    split at hrk
    · obtain ⟨n, hn, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
      obtain ⟨b, hb, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
      split at hrk
      · rename_i hbt
        have hbt' : b = true := by simpa using hbt
        subst hbt'
        have hlf : (∃ a ep, ar.nodes.val[w.val]? = some (.Load a ep)) ∨
            (∃ k, ar.nodes.val[w.val]? = some (.Fresh k)) := by
          have hget : ar.nodes.val[w.val]? = some n := by
            unfold ssa_sym.sym.Arena.get at hn
            obtain ⟨i, hi, hn⟩ := (bind_eq_ok _ _ _).mp hn
            obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hn
            have ei : UScalar.cast .Usize w = i := by
              first | exact Result.ok_injective hi | (simp only [lift] at hi; exact Result.ok_injective hi)
            have iv : i.val = w.val := by
              rw [← ei]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
            rw [← iv]; exact List.getElem?_eq_getElem hlt
          cases n with
          | Load a ep => exact .inl ⟨a, ep, hget⟩
          | Fresh k => exact .inr ⟨k, hget⟩
          | _ => simp at hb
        obtain ⟨b1, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
        split at hrk
        · obtain ⟨b2, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          split at hrk
          · obtain ⟨b3, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            split at hrk
            · have e := Result.ok_injective hrk; cases e; exact .inl hp
            · obtain ⟨tg, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              obtain ⟨sz, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              rw [BeamcProofs.Ssa.push_ok _ _ _ hrk] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact .inl hp
              · rw [List.mem_singleton] at hp; subst hp
                exact .inr ⟨rfl, hlf⟩
          · obtain ⟨b3, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            split at hrk
            · have e := Result.ok_injective hrk; cases e; exact .inl hp
            · obtain ⟨b4, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
              split at hrk
              · have e := Result.ok_injective hrk; cases e; exact .inl hp
              · obtain ⟨b5, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                split at hrk
                · have e := Result.ok_injective hrk; cases e; exact .inl hp
                · obtain ⟨tg, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                  obtain ⟨sz, -, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
                  rw [BeamcProofs.Ssa.push_ok _ _ _ hrk] at hp
                  rcases List.mem_append.mp hp with hp | hp
                  · exact .inl hp
                  · rw [List.mem_singleton] at hp; subst hp
                    exact .inr ⟨rfl, hlf⟩
        · have e := Result.ok_injective hrk; cases e; exact .inl hp
      · have e := Result.ok_injective hrk; cases e; exact .inl hp
    · have e := Result.ok_injective hrk; cases e; exact .inl hp
  unfold certcheck_mach.known_terms at h
  obtain ⟨⟨v, i, v1, i1, v2, i2, i3, v3, v4, v5, v6, v7, i4, i5, i6, v8, i7, v9, v10, v11, v12, out1⟩, h0, h1⟩ :=
    (bind_eq_ok _ _ _).mp h
  have hmem0 : ∀ p ∈ out1.val,
      (∃ a ep, ar.nodes.val[p.1.val]? = some (.Load a ep)) ∨
      (∃ k, ar.nodes.val[p.1.val]? = some (.Fresh k)) := by
    unfold certcheck_mach.known_terms_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s : alloc.vec.Vec (U32 × U64 × I64) × Usize =>
        ∀ p ∈ s.1.val,
          (∃ a ep, ar.nodes.val[p.1.val]? = some (.Load a ep)) ∨
          (∃ k, ar.nodes.val[p.1.val]? = some (.Fresh k)))
      (fun r => ∀ p ∈ r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val,
        (∃ a ep, ar.nodes.val[p.1.val]? = some (.Load a ep)) ∨
        (∃ k, ar.nodes.val[p.1.val]? = some (.Fresh k)))
      ?_ ?_ _ _ (fun _ hp => by simp [alloc.vec.Vec.new] at hp) h0
    · rintro ⟨out, j⟩ y' hP step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', hrk, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step; cases e
        intro p hp
        rcases rkw_lf hrk p hp with hp | ⟨hp1, hlf⟩
        · exact hP p hp
        · exact hp1 ▸ hlf
      · cases Result.ok_injective step
    · rintro ⟨out, j⟩ y' hP step
      unfold certcheck_mach.known_terms_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨⟨r, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step; cases e; exact hP
  unfold certcheck_mach.known_terms_loop1 at h1
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : alloc.vec.Vec (U32 × U64 × I64) × Usize =>
      ∀ p ∈ s.1.val,
        (∃ a ep, ar.nodes.val[p.1.val]? = some (.Load a ep)) ∨
        (∃ k, ar.nodes.val[p.1.val]? = some (.Fresh k)))
    (fun r : alloc.vec.Vec (U32 × U64 × I64) =>
      ∀ p ∈ r.val,
        (∃ a ep, ar.nodes.val[p.1.val]? = some (.Load a ep)) ∨
        (∃ k, ar.nodes.val[p.1.val]? = some (.Fresh k)))
    ?_ ?_ _ _ hmem0 h1
  · rintro ⟨out, j⟩ y' hP step
    unfold certcheck_mach.known_terms_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, wd, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out', hrk, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; cases e
      intro p hp
      rcases rkw_lf hrk p hp with hp | ⟨hp1, hlf⟩
      · exact hP p hp
      · exact hp1 ▸ hlf
    · cases Result.ok_injective step
  · rintro ⟨out, j⟩ y' hP step
    unfold certcheck_mach.known_terms_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, wd, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out', -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step; cases e; exact hP

theorem name_known_mem_tag {ar : Arena} {st st' : MState}
    (h : certcheck_mach.name_known ar st = ok st') :
    ∀ x ∈ st'.terms.val, x ∈ st.terms.val ∨
      ((∀ e ∈ st.tags.val, e.1 ≠ x) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ x)) := by
  unfold certcheck_mach.name_known at h
  obtain ⟨known, hkt, h⟩ := (bind_eq_ok _ _ _).mp h
  have hkm := known_terms_mem_full hkt
  unfold certcheck_mach.name_known_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : MState × Usize => ∀ x ∈ s.1.terms.val, x ∈ st.terms.val ∨
      ((∀ e ∈ st.tags.val, e.1 ≠ x) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ x)))
    (fun r : MState => ∀ x ∈ r.terms.val, x ∈ st.terms.val ∨
      ((∀ e ∈ st.tags.val, e.1 ≠ x) ∧ (∀ e ∈ st.sizes.val, e.1 ≠ x)))
    ?_ ?_ _ _ (fun _ h => .inl h) h
  · rintro ⟨s, i⟩ y' hT' step
    unfold certcheck_mach.name_known_loop.body at step; try dsimp only at step
    split at step
    · obtain ⟨⟨w, tg, sz⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
      have hw : (w, tg, sz) ∈ known.val := by rw [← hv.symm]; exact List.getElem_mem hl
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; cases e
      intro x hx
      split at hbr
      · have e := Result.ok_injective hbr; subst e; exact hT' x hx
      · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT' x hx
        · rw [List.mem_singleton] at hx; subst hx; exact (hkm (x, tg, sz) hw).2.1
    · cases Result.ok_injective step
  · rintro ⟨s, i⟩ y' hT' step
    unfold certcheck_mach.name_known_loop.body at step; try dsimp only at step
    split at step
    · obtain ⟨⟨w, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step; cases e; exact hT'

theorem name_known_shape {ar : Arena} {st st' : MState}
    (h : certcheck_mach.name_known ar st = ok st') :
    ∃ T', (∀ x ∈ T'.val, x ∈ st.terms.val ∨ (∃ e ∈ st.regs.val, e.2 = x) ∨ (∃ c ∈ st.mem.val, c.2.2 = x)) ∧
      st' = { st with terms := T' } := by
  unfold certcheck_mach.name_known at h
  obtain ⟨known, hkt, h⟩ := (bind_eq_ok _ _ _).mp h
  have hkm := known_terms_mem hkt
  unfold certcheck_mach.name_known_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : MState × Usize => ∃ T',
      (∀ x ∈ T'.val, x ∈ st.terms.val ∨ (∃ e ∈ st.regs.val, e.2 = x) ∨ (∃ c ∈ st.mem.val, c.2.2 = x)) ∧
      s.1 = { st with terms := T' })
    (fun r : MState => ∃ T',
      (∀ x ∈ T'.val, x ∈ st.terms.val ∨ (∃ e ∈ st.regs.val, e.2 = x) ∨ (∃ c ∈ st.mem.val, c.2.2 = x)) ∧
      r = { st with terms := T' })
    ?_ ?_ _ _ ⟨st.terms, fun _ h => .inl h, rfl⟩ h
  · rintro ⟨s, i⟩ y' ⟨T', hT', hs⟩ step
    unfold certcheck_mach.name_known_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨w, tg, sz⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
      have hw : (w, tg, sz) ∈ known.val := by rw [← hv.symm]; exact List.getElem_mem hl
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      cases e
      refine ⟨v, fun x hx => ?_, by dsimp only at hs ⊢; rw [hs]⟩
      split at hbr
      · have e := Result.ok_injective hbr; subst e
        exact hT' x (by have hs' : s = { st with terms := T' } := hs; rw [hs'] at hx; exact hx)
      · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT' x (by have hs' : s = { st with terms := T' } := hs; rw [hs'] at hx; exact hx)
        · rw [List.mem_singleton] at hx; subst hx; exact .inr (hkm (x, tg, sz) hw)
    · have e := Result.ok_injective step
      cases e
  · rintro ⟨s, i⟩ y' ⟨T', hT', hs⟩ step
    unfold certcheck_mach.name_known_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨w, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      cases e
      exact ⟨T', hT', hs⟩

theorem contains_of_mem {xs : Slice U32} {x : U32} (hx : x ∈ xs.val) :
    certcheck_mach.contains xs x = ok true := by
  unfold certcheck_mach.contains certcheck_mach.contains_loop
  suffices h : ∀ (i : Usize) (f : Bool),
      i.val ≤ xs.val.length →
      (f = true ∨ ∃ j, ∃ hj : j < xs.val.length, i.val ≤ j ∧ xs.val[j] = x) →
      loop (fun p : Usize × Bool => certcheck_mach.contains_loop.body xs x p.1 p.2) (i, f) = ok true by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact h 0#usize false (Nat.zero_le _) (.inr ⟨j, hj, Nat.zero_le _, rfl⟩)
  intro i f hle hor
  generalize hrem : xs.val.length - i.val = n
  induction n generalizing i f with
  | zero =>
    have hi : i.val = xs.val.length := by omega
    rw [loop.eq_1]
    unfold certcheck_mach.contains_loop.body; dsimp only
    rw [if_neg (by show ¬ i < Slice.len xs; simp [Slice.len]; omega)]
    rcases hor with rfl | ⟨j, hj, hij, -⟩
    · simp only [bind_ok]
    · omega
  | succ m ih =>
    rw [loop.eq_1]
    unfold certcheck_mach.contains_loop.body; dsimp only
    have hlt : i.val < xs.val.length := by omega
    rw [ite_eq_left (by show i < Slice.len xs; simp [Slice.len]; exact hlt)]
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hget : Slice.index_usize xs i = ok xs.val[i.val] := by
        simp [Slice.index_usize, hlt]
      rw [hget]
      obtain ⟨next, hi_add, hnv⟩ : ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        have hlen := xs.property
        cases h : i + 1#usize <;> simp_all <;> scalar_tac
      rw [hi_add]
      by_cases heq : xs.val[i.val] = x
      · simp only [heq, ↓reduceIte, decide_true, bind_ok]
        exact ih next true (by omega) (.inl rfl) (by omega)
      · rcases hor with h | ⟨j, hj, hij, hxj⟩
        · cases h
        · have hne : i.val ≠ j := fun h => heq (by simpa [h] using hxj)
          simp only [bind_ok]
          exact ih next (decide (xs.val[i.val] = x)) (by omega)
            (.inr ⟨j, hj, by omega, hxj⟩) (by omega)
    · simp only [↓reduceIte, bind_ok]

/-- **Soundness of `name_known`**: any `TermWord` after `name_known` was already a `TermWord`
before it (new terms carry no tag or size facts). -/
theorem name_known_termWord {ar : Arena} {st st' : MState}
    (h : certcheck_mach.name_known ar st = ok st')
    {b : U32} {k : I64} {wd : U8} (tw : Region.TermWord b k wd st') :
    Region.TermWord b k wd st := by
  obtain ⟨T', -, hst'⟩ := name_known_shape h
  have hmem := name_known_mem_tag h b (by
    simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem tw.1)
  have htags : st'.tags = st.tags := by rw [hst']
  have hsizes : st'.sizes = st.sizes := by rw [hst']
  rcases hmem with hb | ⟨hnt, -⟩
  · refine ⟨?_, tw.2.1, ?_⟩
    · exact contains_of_mem (by simpa [BeamcProofs.Ssa.deref_val] using hb)
    · obtain ⟨tag, hft, hbc⟩ := tw.2.2
      refine ⟨tag, by rwa [htags] at hft, ?_⟩
      rcases hbc with hb' | hl'
      · left; simpa [Region.boxedTest, hsizes] using hb'
      · exact .inr hl'
  · exfalso
    obtain ⟨tag, hft, hbc⟩ := tw.2.2
    rw [htags] at hft
    have hmax := fact_of_all_ne (by simpa [BeamcProofs.Ssa.deref_val] using hnt) hft
    subst hmax
    rcases hbc with hb | hl
    · unfold Region.boxedTest at hb
      split at hb
      · rename_i heq; exact absurd heq (by unfold abi.TAG_PRIMARY_BOXED core.num.U64.MAX; decide)
      · exact absurd (Result.ok_injective hb) (by decide)
    · unfold Region.consTest at hl
      split at hl
      · rename_i heq; exact absurd heq (by unfold abi.TAG_PRIMARY_LIST core.num.U64.MAX; decide)
      · exact absurd (Result.ok_injective hl) (by decide)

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
        obtain ⟨nc, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨Tnk, hTnk, rfl⟩ : ∃ Tnk,
            (∀ x ∈ Tnk.val, x ∈ st1.terms.val ∨ (∃ e ∈ st1.regs.val, e.2 = x) ∨ (∃ c ∈ st1.mem.val, c.2.2 = x)) ∧
            st2a = { st1 with terms := Tnk } := by
          split at hnk
          · exact name_known_shape hnk
          · exact ⟨st1.terms, fun _ h => .inl h, (Result.ok_injective hnk).symm⟩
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
        refine ⟨stp, ws, c, ar1, st1, st2, v, st3, ?_, hg, ⟨Tnk, hTnk, hst2⟩, loop1_zero hv, w,
          ⟨v1, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv1, rfl⟩, len, fun j hj hj' => ⟨(all j hj hj').1, (all j hj hj').2.1, (all j hj hj').2.2.1⟩,
          by have := barrierMem_spec hcm; simpa only [BeamcProofs.Ssa.deref_val] using this⟩
        exact hidx
    · have e := Result.ok_injective h
      simp at e
  · have e := Result.ok_injective h
    simp at e

end BeamcProofs.CertCheck.FinishBarrier
