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

/-- What loop 1 keeps: every term it has (`vc`) that was not one of the old terms `L0` has no tag
fact (`fact_of` returns `MAX`), while the flag is set (`BAR-RESULT-UNTAGGED`). -/
def Untagged (tg : alloc.vec.Vec (U32 × U64)) (L0 : List U32) (vc : List U32) : Prop :=
  ∀ x ∈ vc, x ∉ L0 → certcheck_mach.fact_of (alloc.vec.Vec.deref tg) x = ok core.num.U64.MAX

theorem loop1_spec {v : alloc.vec.Vec U32} {tg : alloc.vec.Vec (U32 × U64)} {terms : Slice U32}
    {ok0 : Bool} {t : Usize} {L0 : List U32}
    {out : alloc.vec.Vec U32} {okOut : Bool} (ht : t.val ≤ terms.val.length)
    (pre : ok0 = true → Untagged tg L0 v.val)
    (h : certcheck_mach.finish_barrier_loop1 v tg terms ok0 t = ok (out, okOut)) :
    out.val = v.val ++ terms.val.drop t.val ∧ (okOut = true → ok0 = true ∧ Untagged tg L0 out.val) := by
  unfold certcheck_mach.finish_barrier_loop1 at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec U32 × Bool × Usize) =>
      certcheck_mach.finish_barrier_loop1.body tg terms x.1 x.2.1 x.2.2)
    (fun x => x.2.2.val ≤ terms.val.length ∧
      x.1.val ++ terms.val.drop x.2.2.val = v.val ++ terms.val.drop t.val ∧
      (x.2.1 = true → ok0 = true ∧ Untagged tg L0 x.1.val))
    (fun y => y.1.val = v.val ++ terms.val.drop t.val ∧
      (y.2 = true → ok0 = true ∧ Untagged tg L0 y.1.val))
    (by
      rintro ⟨v1, o1, t1⟩ ⟨v2, o2, t2⟩ ⟨hl, hi, hu⟩ step
      dsimp only at hl hi hu ⊢
      unfold certcheck_mach.finish_barrier_loop1.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v3, hv3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨t3, ht3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        try dsimp only
        obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
        have e3 := BeamcProofs.Ssa.add1_ok _ _ ht3
        have hlt' : t1.val < terms.val.length := by simpa [Slice.len] using hlt
        have hpush := BeamcProofs.Ssa.push_ok _ _ _ hv3
        refine ⟨by omega, ?_, ?_⟩
        · rw [hpush, e3, ← hi, List.drop_eq_getElem_cons hxl]
          simp
        · intro ho
          -- the new flag is the old one, or `false` (a new term with a tag fact)
          have keep : o1 = true ∧ (terms.val[t1.val] ∈ v1.val ∨
              certcheck_mach.fact_of (alloc.vec.Vec.deref tg) terms.val[t1.val] =
                ok core.num.U64.MAX) := by
            cases b with
            | true =>
              simp only [↓reduceIte, ok.injEq] at ho3
              subst ho3
              refine ⟨ho, .inl ?_⟩
              simpa [alloc.vec.Vec.deref] using BeamcProofs.CertCheck.Region.contains_mem hb
            | false =>
              try simp only [Bool.false_eq_true, ↓reduceIte] at ho3
              try dsimp only at ho3
              obtain ⟨i2, hi2, ho3⟩ := (bind_eq_ok _ _ _).mp ho3
              by_cases e5 : i2 = core.num.U64.MAX
              · subst e5
                simp at ho3
                subst ho3
                exact ⟨ho, .inr hi2⟩
              · simp [e5] at ho3
                subst ho3
                cases ho
          obtain ⟨o0, u⟩ := hu keep.1
          refine ⟨o0, fun y hy hy0 => ?_⟩
          rw [hpush] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact u y hy hy0
          · have ey : y = terms.val[t1.val] := by simpa using hy
            subst ey
            rcases keep.2 with hm | hf
            · exact u _ hm hy0
            · exact hf
      · have e := Result.ok_injective step
        simp at e)
    (by
      rintro ⟨v1, o1, t1⟩ y ⟨hl, hi, hu⟩ step
      dsimp only at hl hi hu ⊢
      unfold certcheck_mach.finish_barrier_loop1.body at step
      dsimp only at step
      split at step
      · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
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
        refine ⟨?_, hu⟩
        rw [← hi, this, List.drop_length, List.append_nil])
  exact post _ _ ⟨ht, rfl, fun ho => ⟨ho, pre ho⟩⟩ h

/-- With `t = 0`, `ok0 = true` and the old terms as `L0`: the result is `v ++ terms`, and when the
flag stays set no new term has a tag fact. -/
theorem loop1_zero {v : alloc.vec.Vec U32} {tg : alloc.vec.Vec (U32 × U64)} {terms : Slice U32}
    {ok0 : Bool} {out : alloc.vec.Vec U32} {okOut : Bool}
    (h : certcheck_mach.finish_barrier_loop1 v tg terms ok0 0#usize = ok (out, okOut)) :
    out.val = v.val ++ terms.val ∧ (okOut = true → ok0 = true ∧
      ∀ x ∈ terms.val, x ∉ v.val →
        certcheck_mach.fact_of (alloc.vec.Vec.deref tg) x = ok core.num.U64.MAX) := by
  obtain ⟨e, u⟩ := loop1_spec (L0 := v.val) (by simp) (fun _ y hy hy0 => absurd hy hy0) h
  try simp only [List.drop_zero] at e
  first
    | refine ⟨e, fun ho => ?_⟩
    | refine ⟨by simpa using e, fun ho => ?_⟩
  obtain ⟨o0, uu⟩ := u ho
  refine ⟨o0, fun x hx hx0 => uu x ?_ hx0⟩
  first
    | (rw [e]; exact List.mem_append_right _ hx)
    | (have e' : out.val = v.val ++ terms.val := by simpa using e
       rw [e']; exact List.mem_append_right _ hx)

/-- Loop 2 started with the flag clear returns it clear. -/
theorem loop2_false {ws : alloc.vec.Vec SegWrite} {ar0 ar2 : Arena} {st0 st3 : MState}
    {j : Usize} {ok2 : Bool}
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws false j = ok (ar2, st3, ok2)) : ok2 = false := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  rw [loop.eq_1] at h
  unfold certcheck_mach.finish_barrier_loop2.body at h
  try dsimp only at h
  split at h <;> (try simp at h) <;> (try exact h.2.2.symm) <;> (try exact h.symm) <;>
    (try (obtain ⟨-, -, rfl⟩ := h; rfl))

/-! ## Loop 2: the barrier's writes -/

/-- A register `r` (as a number) is written by entry `j` of `ws`. -/
def WritesReg (ws : List SegWrite) (j r : Nat) : Prop :=
  ∃ (h : j < ws.length) (r' : U32), ws[j].loc = .Reg r' ∧ r'.val = r

/-- **What the write loop did** from `(ar0, st0)` over the first `j` writes: the arena grew by
fresh nodes only, only the register table changed (and it stays sorted), no write was to memory
(when accepted), and every register holds what it held before (when no write so far named it) or
the node of a write that named it: that write's value, or (a `NONE` value) a node at or above the
old arena's length. -/
def WritesInv (ws : List SegWrite) (ar0 : Arena) (st0 : MState)
    (ar1 : Arena) (st1 : MState) (ok1 : Bool) (j : Nat) : Prop :=
  BeamcProofs.CertCheck.ApplyGc.FreshGrow ar0 ar1 ∧ st1 = { st0 with regs := st1.regs } ∧
    Sorted st1.regs.val ∧ j ≤ ws.length ∧
    (ok1 = true → ∀ j' (hj : j' < j) (hj' : j' < ws.length), ∀ a wd, ws[j'].loc ≠ .Mem a wd) ∧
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
    {ok2 : Bool} (hf : st0.flags = ssa_sym.sym.NONE) (hs : Sorted st0.regs.val)
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws true 0#usize = ok (ar2, st3, ok2)) :
    ok2 = true → WritesInv ws.val ar0 st0 ar2 st3 ok2 ws.val.length := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Bool × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => WritesInv ws.val ar0 st0 x.1 x.2.1 x.2.2.1 x.2.2.2.val)
    (fun y => y.2.2 = true → WritesInv ws.val ar0 st0 y.1 y.2.1 y.2.2 ws.val.length)
    ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, st1, ok1, j⟩ ⟨ar1', st1', ok1', j'⟩ I step
    dsimp only at I ⊢
    obtain ⟨fg, est, srt, hjl, nomem, regs⟩ := I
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
        obtain ⟨⟨st4, ok4⟩, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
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
          obtain ⟨st2, hrs, hst⟩ := (bind_eq_ok _ _ _).mp hst
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨srt2, est2, iff2⟩ := reg_set_spec srt hrs
          refine ⟨fg3, ?_, srt2, by omega, fun hok' j'' hj'' hjl'' a wd => ?_, fun r' y hr => ?_⟩
          · rw [est2, est]
          · rw [ej] at hj''
            rcases Nat.lt_or_ge j'' j.val with hlt2 | hge2
            · exact nomem hok j'' hlt2 hjl'' a wd
            · have : j'' = j.val := by omega
              subst this; rw [hloc]; simp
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
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨fg3, est, srt, by omega, (fun h => by cases h), fun r' y hr => ?_⟩
          exact oldR r' y hr (fun hj ⟨_, r'', hl, _⟩ => by rw [hloc] at hl; cases hl)
        | Flags =>
          rw [hloc] at hst
          dsimp only at hst
          have e := Result.ok_injective hst
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨fg3, ?_, srt, by omega, fun hok' j'' hj'' hjl'' a wd => ?_, fun r' y hr => ?_⟩
          · rw [est]; simp [hf]
          · rw [ej] at hj''
            rcases Nat.lt_or_ge j'' j.val with hlt2 | hge2
            · exact nomem hok j'' hlt2 hjl'' a wd
            · have : j'' = j.val := by omega
              subst this; rw [hloc]; simp
          · exact oldR r' y hr (fun hj ⟨_, r'', hl, _⟩ => by rw [hloc] at hl; cases hl)
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ar1, st1, ok1, j⟩ ⟨ar1', st1', ok1'⟩ I step hok
    dsimp only at I hok ⊢
    obtain ⟨fg, est, srt, hjl, nomem, regs⟩ := I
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
      · rename_i hok0
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact absurd hok hok0
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      try dsimp only
      have : j.val = ws.val.length := by
        have : ¬ j.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega
      rw [← this]
      exact ⟨fg, est, srt, hjl, nomem, regs⟩
  · dsimp only
    refine ⟨⟨List.prefix_refl _, id, fun _ k hk nd hnd => by
      have := (List.getElem?_eq_some_iff.mp hnd).1; omega⟩, by cases st0; rfl, hs, by simp,
      fun _ j' hj => by simp at hj, fun r y hr => .inl ⟨hr, fun j' hj => by simp at hj⟩⟩


/-! ## Loop 0: the writes with the results bound -/

def BindInv (stp : opt_verify.seg.SymStep) (results : Slice U32) (ws : List SegWrite) (k i : Nat) :
    Prop :=
  ws.length = i ∧ i ≤ stp.writes.val.length ∧ k ≤ results.val.length ∧
    ∀ j (hj : j < ws.length) (hj' : j < stp.writes.val.length),
      ws[j].loc = stp.writes.val[j].loc ∧
      (stp.writes.val[j].val = ssa_sym.sym.NONE → ws[j].val = ssa_sym.sym.NONE) ∧
      (ws[j].val ≠ ssa_sym.sym.NONE → ws[j].val ∈ results.val)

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
            (x ≠ ssa_sym.sym.NONE → x ∈ results.val) ∧ k3.val ≤ results.val.length ∧ ok3 = true := by
          split at hb
          · rename_i hn
            obtain ⟨l, hl, hb⟩ := (bind_eq_ok _ _ _).mp hb
            rw [loc_clone] at hl
            cases Result.ok_injective hl
            obtain ⟨ws4, hws4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            exact ⟨_, BeamcProofs.Ssa.push_ok _ _ _ hws4, fun _ => rfl, fun h => absurd rfl h, hlk, hok1⟩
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
                fun _ => List.getElem_mem _, by omega, hok1⟩
            · have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, -, rfl⟩ := e
              simp at hok2
        obtain ⟨x, hws3, hn, hr, hk3, rfl⟩ := key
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
          exact ⟨rfl, hn, hr⟩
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

/-! ## The whole step -/

/-- **What an accepted `finish_barrier` is.** The step at `step` is a barrier; `ws` its writes
with every non-`NONE` value one of the results (`loop0`; which write gets which result is not
stated); `barrier_gc_step` (a collecting barrier's
`gc_boundary`, or, with no roots, nothing) accepted with carried words `c` at `(ar1, st1)`; then
the new epoch with memory `c`, no flags, the term facts appended (a new one with no tag fact,
`BAR-RESULT-UNTAGGED`), the writes (`WritesInv` from the
new epoch's state) and the epoch's register snapshot. -/
def FinishOut (s : opt_verify.seg.Segment) (ar : Arena) (st : MState) (step : U32)
    (results terms : Slice U32) (ar' : Arena) (st' : MState) : Prop :=
  ∃ (stp : opt_verify.seg.SymStep) (ws : alloc.vec.Vec SegWrite) (c : alloc.vec.Vec (U32 × U8 × U32))
    (ar1 : Arena) (st1 : MState) (st2 : MState) (v : alloc.vec.Vec U32) (st3 : MState),
    s.steps.val[step.val]? = some stp ∧
    certcheck_mach.barrier_gc_step ar st stp.kind (alloc.vec.Vec.deref ws) = ok (some c, ar1, st1) ∧
    certcheck_mach.new_epoch st1 = ok st2 ∧
    v.val = st2.terms.val ++ terms.val ∧
    WritesInv ws.val ar1
      { st2 with flags := ssa_sym.sym.NONE, mem := c, terms := v, mem_facts := alloc.vec.Vec.len c }
      ar' st3 true ws.val.length ∧
    (∃ v1 : alloc.vec.Vec (U32 × U32), v1.val = st3.regs.val ∧ st' = { st3 with epoch_regs := v1 }) ∧
    -- the writes are the step's locations; a non-`NONE` value is one of the results
    ws.val.length = stp.writes.val.length ∧
    (∀ j (hj : j < ws.val.length) (hj' : j < stp.writes.val.length),
      ws.val[j].loc = stp.writes.val[j].loc ∧
      (stp.writes.val[j].val = ssa_sym.sym.NONE → ws.val[j].val = ssa_sym.sym.NONE) ∧
      (ws.val[j].val ≠ ssa_sym.sym.NONE → ws.val[j].val ∈ results.val)) ∧
    -- `BAR-RESULT-UNTAGGED`: a result that was not a term before has no tag fact
    ∀ x ∈ terms.val, x ∉ st2.terms.val →
      certcheck_mach.fact_of (alloc.vec.Vec.deref st2.tags) x = ok core.num.U64.MAX

theorem new_epoch_eq {st st2 : MState} (h : certcheck_mach.new_epoch st = ok st2) :
    ∃ (i : U32) (v : alloc.vec.Vec (U32 × U32)), st.epoch + 1#u32 = ok i ∧ v.val = st.regs.val ∧
      st2 = { st with
        mem := alloc.vec.Vec.new _, epoch := i, epoch_regs := v,
        heap0 := ssa_sym.sym.NONE, room := 0#i64, mem_facts := 0#usize } := by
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
        obtain ⟨⟨v, okv⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st3, ok2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, -⟩ := e
        have okt : okv = true := by
          cases okv
          · exact absurd (loop2_false h2) (by simp)
          · rfl
        subst okt
        obtain ⟨hvv, hvu⟩ := loop1_zero hv
        obtain ⟨-, untag⟩ := hvu rfl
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
        refine ⟨stp, ws, c, ar1, st1, st2, v, st3, ?_, hg, hst2, hvv, w,
          ⟨v1, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv1, rfl⟩, len, all, untag⟩
        exact hidx
    · have e := Result.ok_injective h
      simp at e
  · have e := Result.ok_injective h
    simp at e

end BeamcProofs.CertCheck.FinishBarrier
