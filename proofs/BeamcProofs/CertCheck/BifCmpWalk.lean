import BeamcProofs.CertCheck.FinishBarrier
import BeamcProofs.CertCheck.MemLeaf
import BeamcProofs.CertCheck.BarrierRow
import BeamcProofs.CertCheck.SubstBound
import BeamcProofs.CertCheck.WalkEpoch

/-!
# BIFCMP-WALK: the walk across the `B_BIFCMP` boundary (P1, 12-19)

`B_BIFCMP` (BIFCMP-FLOAT-NOT-BARRIER) is a target-only, non-collecting epoch boundary of
`next_event`: the arguments are resolved, the writes (`cret`, the clobbers) applied in the state
before the call, the flags forgotten, and a new epoch starts whose entry-memory facts are the
current frame's stack writes the call keeps (**NONCOLLECT-FRAME-CARRY**,
`noncollect_frame_carry`: a write is carried only if no later write of the epoch may overlap it).
Registers keep their nodes, so the valuation, the environment and the pins are unchanged.

* `frameCarry_spec`: every carried write is a write of the epoch with every later write apart
  (`disjoint_in`);
* `carried_holds`: such a write's word is in the machine's memory (`HoldsM.mem`, the writes in
  order, the later ones apart: `MemReadSem.read_split`);
* `cohAt_newEpochCarry`: the new epoch keeps `CohAt` (its entry memory the path's prophecy
  `ma (e + 1) = R'.mem`, `MEMAT-PROPHECY`; the carried writes hold there; the region facts are the
  old ones, the young heap gone);
* `cohAtP_bifcmp`: one iteration at a `B_BIFCMP` step keeps `CohAtP P`.
  `cohAt_bifcmp` is its `P := True` case, whose `eff` cannot hold at a real step (EFF-ENV-FIXED,
  `BifCmpEffEnv.eff_termCmp_false`): use `cohAtP_bifcmp` at `Walk.WalkEnv`, which fixes
  `E.termCmpWord`.
-/

namespace BeamcProofs.CertCheck.BifCmpWalk

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.Ssa (bind_eq_ok)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-- Every write of `st`'s epoch from index `j0` on is apart from `(a, w)` (`disjoint_in`). -/
def LaterApart (ar : Arena) (st : MState) (a : U32) (w : U8) (j0 : Nat) : Prop :=
  ∀ j (hj : j < st.mem.val.length), j0 ≤ j →
    certcheck_mach.disjoint_in ar st a w st.mem.val[j].1 st.mem.val[j].2.1 = ok true

theorem frameKept_loop {ar : Arena} {st : MState} {a : U32} {w : U8} {j0 : Usize}
    (h : certcheck_mach.frame_write_kept_loop ar st a w true j0 = ok true) :
    LaterApart ar st a w j0.val := by
  unfold certcheck_mach.frame_write_kept_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Bool × Usize) => certcheck_mach.frame_write_kept_loop.body ar st a w x.1 x.2)
    (fun x => j0.val ≤ x.2.val ∧ (x.1 = true → ∀ j (hj : j < st.mem.val.length), j0.val ≤ j →
      j < x.2.val → certcheck_mach.disjoint_in ar st a w st.mem.val[j].1 st.mem.val[j].2.1 = ok true))
    (fun y => y = true → LaterApart ar st a w j0.val) ?_ ?_ (true, j0) true
    ⟨le_refl _, fun _ j _ h1 h2 => absurd h2 (by dsimp only at *; omega)⟩ h rfl
  · rintro ⟨k1, j1⟩ ⟨k2, j2⟩ ⟨hle, I⟩ step
    dsimp only at I hle ⊢
    unfold certcheck_mach.frame_write_kept_loop.body at step
    (try dsimp only at step) <;> split at step
    · rename_i hk1
      (try dsimp only at step) <;> split at step
      · obtain ⟨⟨i1, i2, i3⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hxl, hxe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        obtain ⟨d, hd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have ej := BeamcProofs.Ssa.add1_ok _ _ hj3
        refine ⟨by omega, fun hdt j hj h1 h2 => ?_⟩
        by_cases hjj : j < j1.val
        · exact I hk1 j hj h1 hjj
        · have hjv : j = j1.val := by omega
          subst hjv
          subst hdt
          have e1 : st.mem.val[j1.val].1 = i1 := by rw [← hxe]
          have e2 : st.mem.val[j1.val].2.1 = i2 := by rw [← hxe]
          rw [e1, e2]; exact hd
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨k1, j1⟩ y ⟨hle, I⟩ step hy
    dsimp only at I hle step ⊢
    unfold certcheck_mach.frame_write_kept_loop.body at step
    (try dsimp only at step) <;> split at step
    · rename_i hk1
      (try dsimp only at step) <;> split at step
      · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨d, hd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · rename_i hge
        intro j hj h1
        have hge' : ¬ j1.val < st.mem.val.length := by simpa [alloc.vec.Vec.len] using hge
        exact I hk1 j hj h1 (by omega)
    · rename_i hk1
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      simp at hk1 hy
      exact absurd hy (by simp [hk1])

/-- **`frame_write_kept`**: a carried write has every later write of the epoch apart. -/
theorem frameKept_spec {ar : Arena} {st : MState} {i : Usize} {a : U32} {w : U8} {v : U32}
    {sk : I64} (h : certcheck_mach.frame_write_kept ar st i a w v sk = ok true) :
    LaterApart ar st a w (i.val + 1) := by
  unfold certcheck_mach.frame_write_kept at h
  split at h
  · simp at h
  obtain ⟨⟨b, k⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨r, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    split at h
    · simp at h
    -- CarryAligned: `k % 8 != 0` is refused
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
    have ej := BeamcProofs.Ssa.add1_ok _ _ hj
    rw [← ej]
    exact frameKept_loop h
  · simp at h

/-- What a carried entry is: a write `k` of the epoch with every later write apart. -/
def Carried (ar : Arena) (st : MState) (e : U32 × U8 × U32) : Prop :=
  ∃ k, ∃ (hk : k < st.mem.val.length), st.mem.val[k] = e ∧ LaterApart ar st e.1 e.2.1 (k + 1)

theorem frameCarry_loop {ar : Arena} {st : MState} {sk : I64}
    {out res : alloc.vec.Vec (U32 × U8 × U32)} {i : Usize}
    (h : certcheck_mach.noncollect_frame_carry_loop ar st out sk i = ok res)
    (hout : ∀ e ∈ out.val, Carried ar st e) : ∀ e ∈ res.val, Carried ar st e := by
  unfold certcheck_mach.noncollect_frame_carry_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.noncollect_frame_carry_loop.body ar st sk x.1 x.2)
    (fun x => ∀ e ∈ x.1.val, Carried ar st e)
    (fun y => ∀ e ∈ y.val, Carried ar st e) ?_ ?_ (out, i) res hout h
  · rintro ⟨o1, i1⟩ ⟨o2, i2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.noncollect_frame_carry_loop.body at step
    (try dsimp only at step) <;> split at step
    · obtain ⟨⟨a, w, v⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hxl, hxe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro e he
      split at ho3
      · rename_i hbt
        subst hbt
        rw [BeamcProofs.Ssa.push_ok _ _ _ ho3] at he
        rcases List.mem_append.mp he with he | he
        · exact I e he
        · simp at he
          subst he
          exact ⟨i1.val, hxl, hxe.symm, frameKept_spec hb⟩
      · cases Result.ok_injective ho3
        exact I e he
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨o1, i1⟩ y I step
    dsimp only at I ⊢
    unfold certcheck_mach.noncollect_frame_carry_loop.body at step
    (try dsimp only at step) <;> split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact I

/-- **`noncollect_frame_carry`, opened**: nothing is carried, or its loop's writes from the stack pointer the barrier
names, its 4th argument, or its 3rd where `sp_args` says the stack pointer follows two operands. -/
theorem frameCarry_cases {ar : Arena} {st : MState} {op : U32} {args : Slice U32}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.noncollect_frame_carry ar st op args = ok carry) :
    carry.val = [] ∨ ∃ (n at1 : Usize) (i1 sb : U32) (sk : I64), certcheck_mach.sp_args op = ok n ∧
      (n = 0#usize → at1 = 3#usize) ∧ args.val[at1.val]? = some i1 ∧ certcheck_mach.base_off ar i1 = ok (sb, sk) ∧
      certcheck_mach.is_sp_entry ar sb = ok true ∧
      certcheck_mach.noncollect_frame_carry_loop ar st (alloc.vec.Vec.new _) sk 0#usize = ok carry := by
  unfold certcheck_mach.noncollect_frame_carry at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨at1, hat, h⟩ := (bind_eq_ok _ _ _).mp h
  have h3 : n = 0#usize → at1 = 3#usize := by
    rintro rfl
    simpa using hat.symm
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  (try dsimp only at h) <;> split at h
  · (try dsimp only at h) <;> split at h
    · cases Result.ok_injective h; exact .inl (by simp)
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hil, hie⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
    obtain ⟨⟨sb, sk⟩, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    (try dsimp only at h) <;> split at h
    · rename_i hb1t
      subst hb1t
      exact .inr ⟨n, at1, i1, sb, sk, hn, h3, by rw [hie]; exact List.getElem?_eq_getElem hil, hsb, hb1, h⟩
    · cases Result.ok_injective h; exact .inl (by simp)
  · cases Result.ok_injective h; exact .inl (by simp)

/-- **NONCOLLECT-FRAME-CARRY, what is carried**: every entry `noncollect_frame_carry` returns is
a write of the epoch with every later write apart. -/
theorem frameCarry_spec {ar : Arena} {st : MState} {op : U32} {args : Slice U32}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.noncollect_frame_carry ar st op args = ok carry) :
    ∀ e ∈ carry.val, Carried ar st e := by
  rcases frameCarry_cases h with h0 | ⟨_, _, _, _, _, -, -, -, -, -, h⟩
  · intro e he; rw [h0] at he; cases he
  · exact frameCarry_loop h (fun e he => by simp at he)

/-- **CarryAligned, one write**: a write `frame_write_kept` carries is at an 8-aligned offset from
its base (`k % 8 != 0` is refused). -/
theorem frameKept_aligned {ar : Arena} {st : MState} {i : Usize} {a : U32} {w : U8} {v : U32}
    {sk : I64} (h : certcheck_mach.frame_write_kept ar st i a w v sk = ok true) :
    ∀ b k, certcheck_mach.base_off ar a = ok (b, k) → k.val % 8 = 0 := by
  intro b0 k0 hbo
  unfold certcheck_mach.frame_write_kept at h
  split at h
  · simp at h
  obtain ⟨⟨b, k⟩, hbk, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hbo] at hbk
  obtain ⟨rfl, rfl⟩ : b0 = b ∧ k0 = k := by
    have := Result.ok_injective hbk; simp only [Prod.mk.injEq] at this; exact this
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨r, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    split at h
    · simp at h
    obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    rename_i hm0
    have sp := IScalar.rem_spec k0 (y := 8#i64) (by decide)
    rw [hm, WP.spec_ok] at sp
    have h8 : (8#i64 : Std.I64).val = 8 := by decide
    rw [h8] at sp
    have m0 : m.val = 0 := by
      first
      | simpa using hm0
      | (have : m = 0#i64 := by simpa using hm0
         rw [this]; simp)
    have t0 : k0.val.tmod 8 = 0 := by rw [← sp, m0]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero t0)
  · simp at h

/-- `noncollect_frame_carry`'s loop keeps any property of the writes `frame_write_kept` accepts. -/
theorem frameCarry_loop_of {ar : Arena} {st : MState} {sk : I64} (Q : U32 × U8 × U32 → Prop)
    (hq : ∀ i a w v, certcheck_mach.frame_write_kept ar st i a w v sk = ok true → Q (a, w, v))
    {out res : alloc.vec.Vec (U32 × U8 × U32)} {i : Usize}
    (h : certcheck_mach.noncollect_frame_carry_loop ar st out sk i = ok res)
    (hout : ∀ e ∈ out.val, Q e) : ∀ e ∈ res.val, Q e := by
  unfold certcheck_mach.noncollect_frame_carry_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.noncollect_frame_carry_loop.body ar st sk x.1 x.2)
    (fun x => ∀ e ∈ x.1.val, Q e)
    (fun y => ∀ e ∈ y.val, Q e) ?_ ?_ (out, i) res hout h
  · rintro ⟨o1, i1⟩ ⟨o2, i2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.noncollect_frame_carry_loop.body at step
    (try dsimp only at step) <;> split at step
    · obtain ⟨⟨a, w, v⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro e he
      split at ho3
      · rename_i hbt
        subst hbt
        rw [BeamcProofs.Ssa.push_ok _ _ _ ho3] at he
        rcases List.mem_append.mp he with he | he
        · exact I e he
        · simp at he
          subst he
          exact hq _ _ _ _ hb
      · cases Result.ok_injective ho3
        exact I e he
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨o1, i1⟩ y I step
    dsimp only at I ⊢
    unfold certcheck_mach.noncollect_frame_carry_loop.body at step
    (try dsimp only at step) <;> split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact I

/-- **CarryAligned** (#2105, P1): every write `noncollect_frame_carry` carries is at an 8-aligned
offset from its base. -/
theorem frameCarry_aligned {ar : Arena} {st : MState} {op : U32} {args : Slice U32}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.noncollect_frame_carry ar st op args = ok carry) :
    ∀ e ∈ carry.val, ∀ b k, certcheck_mach.base_off ar e.1 = ok (b, k) → k.val % 8 = 0 := by
  rcases frameCarry_cases h with h0 | ⟨_, _, _, _, sk, -, -, -, -, -, h⟩
  · intro e he; rw [h0] at he; cases he
  · exact frameCarry_loop_of (sk := sk)
      (fun (e : U32 × U8 × U32) => ∀ b k, certcheck_mach.base_off ar e.1 = ok (b, k) → k.val % 8 = 0)
      (fun _ _ _ _ hk => frameKept_aligned hk) h (fun e he => by simp at he)

/-- **A carried write holds in the machine's memory** (`HoldsM.mem`: the epoch's writes in order;
the later ones apart, `MemReadSem.read_split`, under the region premise `disjoint_in_sound`). -/
theorem carried_holds {R : Reads} {ar : Arena} {st : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ) {e : U32 × U8 × U32}
    (he : Carried ar st e) : R.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
  obtain ⟨k, hk, rfl, apart⟩ := he
  obtain ⟨M, -, hmem⟩ := hc.hm.mem
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
  have reg := BeamcProofs.CertCheck.Region.regionApart_of (List.prefix_refl _) hc.pv val
    hc.region.apart
  have h8 : (8 : Nat) = 1 ∨ (8 : Nat) = 2 ∨ (8 : Nat) = 4 ∨ (8 : Nat) = 8 := by decide
  have w8 : st.mem.val[k].2.1 = 8#u8 := hc.mem8 _ (List.getElem_mem hk)
  have drop : ∀ x ∈ st.mem.val.drop (k + 1),
      BeamcProofs.CertCheck.MemReadSem.ByteApart ((fun y : U32 => ρ y.val) x.1) 8
        ((fun y : U32 => ρ y.val) st.mem.val[k].1) 8 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    have hj' : k + 1 + j < st.mem.val.length := by simp at hj; omega
    have wx : st.mem.val[k + 1 + j].2.1 = 8#u8 := hc.mem8 _ (List.getElem_mem hj')
    have d := BeamcProofs.CertCheck.MemReadSem.disjoint_in_sound val reg
      (by rw [w8]; decide) (by rw [wx]; decide) (apart (k + 1 + j) hj' (by omega))
    rw [w8, wx] at d
    exact ⟨d.2, d.1⟩
  have htake : st.mem.val.take (k + 1) = st.mem.val.take k ++ [st.mem.val[k]] := by
    rw [List.take_succ, List.getElem?_eq_getElem hk]; rfl
  rw [hmem]
  show (BeamcProofs.CertCheck.MemReadSem.applyWrites (fun y : U32 => ρ y.val) M st.mem.val).readSized
    (ρ st.mem.val[k].1.val) 8 = ρ st.mem.val[k].2.2.val
  rw [BeamcProofs.CertCheck.MemReadSem.read_split M st.mem.val (k + 1) _ h8 drop, htake]
  unfold BeamcProofs.CertCheck.MemReadSem.applyWrites
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

set_option maxHeartbeats 3000000 in
/-- **The new epoch of a `B_BIFCMP` boundary keeps `CohAt`**: the flags forgotten, a new epoch
whose entry memory is the path's prophecy (`memOpen`, `MEMAT-PROPHECY`) and whose entry-memory
facts are the carried frame writes (they hold there: `carried_holds`); registers, arena,
environment, valuation and pins unchanged; the region facts are the old ones (the stack bounds
and term facts kept, the young heap gone). `R` is the state before the call with the call's
registers (`regEq`), `R'` after it: the call writes memory (`ctx` fields, the return-address slot
below `sp`), so only the carried addresses are required unchanged (`kept`, FRAME-KEPT). -/
theorem cohAtP_newEpochCarry {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) {ar : Arena} {st st3 : MState} {op : U32}
    {args : Slice U32} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (regEq : R'.reg = R.reg)
    (kept : ∀ E ρ φ, Coh Zn R ar st E ρ φ → P E → ∀ e ∈ carry.val,
      R'.mem.read64 (ρ e.1.val) = R.mem.read64 (ρ e.1.val))
    (hcar : certcheck_mach.noncollect_frame_carry ar { st with flags := ssa_sym.sym.NONE } op args =
      ok carry)
    (hne : certcheck_mach.new_epoch { st with flags := ssa_sym.sym.NONE } = ok st3)
    (memOpen : ma.Carries st.epoch.val st3.epoch.val R'.mem)
    (sia : InArena (ar, { st3 with mem := carry, mem_facts := alloc.vec.Vec.len carry })) :
    CohAtP P Zn R' hv cm ma vn pin lits (ar, { st3 with mem := carry, mem_facts := alloc.vec.Vec.len carry }) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨ie, ve, hie, hve, est3⟩ := FinishBarrier.new_epoch_eq hne
  subst est3
  -- the carried writes are writes of the epoch, every later write apart, so they hold
  have car := frameCarry_spec hcar
  have hold : ∀ e ∈ carry.val, R'.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
    intro e he
    obtain ⟨k, hk, hke, apart⟩ := car e he
    have hcF : Coh Zn R ar { st with flags := ssa_sym.sym.NONE } E ρ φ :=
      ⟨hc.pv, hc.fv, ⟨hc.hm.regs, fun hne => absurd none_val hne, hc.hm.mem, hc.hm.facts, hc.hm.view⟩,
        hc.noOvf, hc.small, hc.mem8,
        hc.region.extend rfl rfl rb (fun _ _ => rfl) (BeamcProofs.CertCheck.Region.RegionSame.refl _),
        hc.memSpCtx⟩
    rw [kept E ρ φ hc hp e he]
    exact carried_holds hcF ⟨k, hk, hke, apart⟩
  have mem8 : ∀ e ∈ carry.val, e.2.1 = 8#u8 := by
    intro e he
    obtain ⟨k, hk, rfl, -⟩ := car e he
    exact hc.mem8 _ (List.getElem_mem hk)
  have memAt : E.memAt ie.val = some R'.mem := by rw [ema]; exact memOpen.1
  have viewAt : E.view = E.memAt.view ie.val := by
    refine hc.hm.view.trans ?_
    rw [ema]; exact memOpen.2.symm
  have hc' : Coh Zn R' ar { { st with flags := ssa_sym.sym.NONE } with
      mem := carry, epoch := ie, epoch_regs := ve, heap0 := ssa_sym.sym.NONE, room := 0#i64,
      mem_facts := alloc.vec.Vec.len carry, ctx_rem_bounds := alloc.vec.Vec.new _ } E ρ φ := by
    refine ⟨hc.pv, hc.fv, ⟨fun r x hx => by rw [regEq]; exact hc.hm.regs r x hx,
      fun hne => absurd none_val hne, ⟨R'.mem, memAt, ?_⟩, ⟨by simp [alloc.vec.Vec.len], fun M hM j hj _ => ?_⟩, viewAt⟩,
      hc.noOvf, hc.small, mem8, ?_, fun x b off0 hx hbo hbc => by
        obtain ⟨k, hk, hke, -⟩ := car x hx
        exact hc.memSpCtx x b off0 (hke ▸ List.getElem_mem hk) hbo hbc⟩
    · exact (BeamcProofs.CertCheck.MemReadSem.applyWrites_facts (ρ := fun y : U32 => ρ y.val)
        R'.mem carry.val hold).symm
    · rw [memAt] at hM
      cases hM
      exact hold _ (List.getElem_mem hj)
    · obtain ⟨hs, hx, -, ht, hnc⟩ := hc.region
      refine ⟨hs, hx, fun b k w _ hh => ?_, ht, hnc⟩
      obtain ⟨-, hr, -⟩ := hh
      exact absurd hr (by show ¬ (0#i64 > 0#i64); decide)
  have cov : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar { { st with flags := ssa_sym.sym.NONE } with
      mem := carry, epoch := ie, epoch_regs := ve, heap0 := ssa_sym.sym.NONE, room := 0#i64,
      mem_facts := alloc.vec.Vec.len carry, ctx_rem_bounds := alloc.vec.Vec.new _ } := by
    intro x hx
    rcases hx with hx | ⟨hne, -⟩
    · rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, h1⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
      · exact cv _ (.inl (.inl ⟨e, he, rfl⟩))
      · obtain ⟨k, hk, rfl, -⟩ := car e he
        exact cv _ (.inl (.inr (.inl ⟨_, List.getElem_mem hk, h1⟩)))
      · exact cv _ (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
      · have he' : e ∈ st.regs.val := by
          have : e ∈ ve.val := he
          rwa [hve] at this
        exact cv _ (.inl (.inl ⟨e, he', rfl⟩))
      · exact cv _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
    · exact absurd rfl hne
  exact ⟨sia.1, sia.2.1, sia.2.2, lb, E, ρ, φ, hc', opq, cov, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩

/-- `cohAtP_newEpochCarry` at `True`. -/
theorem cohAt_newEpochCarry (R R' : Reads) {ar : Arena} {st st3 : MState} {op : U32}
    {args : Slice U32} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (regEq : R'.reg = R.reg)
    (kept : ∀ E ρ φ, Coh Zn R ar st E ρ φ → ∀ e ∈ carry.val,
      R'.mem.read64 (ρ e.1.val) = R.mem.read64 (ρ e.1.val))
    (hcar : certcheck_mach.noncollect_frame_carry ar { st with flags := ssa_sym.sym.NONE } op args =
      ok carry)
    (hne : certcheck_mach.new_epoch { st with flags := ssa_sym.sym.NONE } = ok st3)
    (memOpen : ma.Carries st.epoch.val st3.epoch.val R'.mem)
    (sia : InArena (ar, { st3 with mem := carry, mem_facts := alloc.vec.Vec.len carry })) :
    CohAt Zn R' hv cm ma vn pin lits (ar, { st3 with mem := carry, mem_facts := alloc.vec.Vec.len carry }) :=
  (cohAtP_newEpochCarry frameStable_true R R' c.toP regEq
    (fun E ρ φ hc _ => kept E ρ φ hc) hcar hne memOpen sia).toCohAt

/-- Some write of the step names register `r`. -/
def WritesReg (ws : List SegWrite) (r : Nat) : Prop := ∃ w ∈ ws, ∃ q : U32, w.loc = .Reg q ∧ q.val = r

open Classical in
/-- **The reads a `B_BIFCMP` step's writes lead to**, before `R` and after `R'` the call: the written
registers and the flags after the call, the other registers and the memory before it.
`StepEffect.regK` keeps every register index the step does not write, and the call's row promises
nothing of an index that is no register of the target, so `R'` itself will not do. The memory: the
step has no memory write, and the call's own (the `ctx` fields, the return-address slot) are not
segment writes. -/
noncomputable def callReads (ws : List SegWrite) (R R' : Reads) : Reads :=
  { R' with reg := fun r => if WritesReg ws r then R'.reg r else R.reg r, mem := R.mem }

/-- `StepEffect.regK` for `callReads`, by construction. -/
theorem callReads_regK {ws : List SegWrite} {R R' : Reads} (r : U32) (h : NoWrite ws (.Reg r)) :
    (callReads ws R R').reg r.val = R.reg r.val := by
  unfold callReads
  dsimp only
  rw [if_neg]
  rintro ⟨w, hw, q, hq, e⟩
  exact h w hw (by rw [hq, UScalar.eq_of_val_eq e])

/-- A written register's word is the one after the call. -/
theorem callReads_written {ws : List SegWrite} {R R' : Reads} {r : Nat} (h : WritesReg ws r) :
    (callReads ws R R').reg r = R'.reg r := by
  unfold callReads; dsimp only; rw [if_pos h]

theorem callReads_held {ws : List SegWrite} {R R' : Reads} {r : Nat}
    (h : ¬ WritesReg ws r → R'.reg r = R.reg r) : R'.reg r = (callReads ws R R').reg r := by
  unfold callReads
  dsimp only
  split
  · rfl
  · exact h (by assumption)

/-- **`CohAtP` for other reads** that agree on the registers the state names, the flags and the
memory. -/
theorem cohAtP_regs {P : WEnv → Prop} {R1 R2 : Reads} {ar : Arena} {st : MState}
    (c : CohAtP P Zn R1 hv cm ma vn pin lits (ar, st))
    (regs : ∀ r x, RegHolds st r x → R2.reg r = R1.reg r) (flags : R2.flagState = R1.flagState)
    (mem : R2.mem = R1.mem) : CohAtP P Zn R2 hv cm ma vn pin lits (ar, st) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, rest⟩ := c
  exact ⟨ba, bm, rb, lb, E, ρ, φ,
    ⟨hc.pv, hc.fv, ⟨fun r x hx => by rw [regs r x hx]; exact hc.hm.regs r x hx,
      fun hne c => by rw [R2.condition_eq_all c, flags, ← R1.condition_eq_all c]; exact hc.hm.flags hne c, by rw [mem]; exact hc.hm.mem, hc.hm.facts, hc.hm.view⟩,
      hc.noOvf, hc.small, hc.mem8, hc.region, hc.memSpCtx⟩, rest⟩

set_option maxHeartbeats 3000000 in
/-- **BIFCMP-WALK: one iteration at a `B_BIFCMP` step keeps `CohAt`**.
The arguments' resolution is a `Chain`; the writes (`cret`, the clobbers, the flags) are a write
step from the reads before the call `R` to `callReads ws R R'` (`eff`, E2's step effect at the
state the resolution leaves), then to `R'` on the registers the state names (`regs1`: the call keeps
those the step does not write). Then the new epoch (`cohAt_newEpochCarry`), where only the carried frame
addresses are required unchanged across the call (`kept`, FRAME-KEPT: the row writes no word at
or above `sp`). Given: an accepted path has no `Bad` event (`nobad`); `memOpen` (`MEMAT-PROPHECY`
at the opening). `eff` and `kept` are asked where `P` holds; `P` must fix `E.termCmpWord`
(`Walk.WalkEnv`) for `eff` to be satisfiable (EFF-ENV-FIXED). -/
theorem cohAtP_bifcmp {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (eff : ∀ {Zn} A S, (∃ a A0 S0, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) =
        ok (a, A0, S0) ∧ A = A0 ∧ S = S0) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ → P E →
      StepEffect (wArena A) E R (callReads (alloc.vec.Vec.deref stp.writes).val R (R'))
        (alloc.vec.Vec.deref stp.writes).val)
    (regs1 : ∀ a A0 S0 A S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      ∀ r x, RegHolds S r x → ¬ WritesReg (alloc.vec.Vec.deref stp.writes).val r →
        (R').reg r = R.reg r)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes)) (cmp : CmpAt cm R st)
    (kept : ∀ a A0 S0 A S carry,
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      certcheck_mach.noncollect_frame_carry A { S with flags := ssa_sym.sym.NONE }
        mach_verify.segprod.B_BIFCMP (alloc.vec.Vec.deref args) = ok carry →
      ∀ E ρ φ, Coh Zn { R' with mem := R.mem } A S E ρ φ → P E → ∀ e ∈ carry.val,
        R'.mem.read64 (ρ e.1.val) = R.mem.read64 (ρ e.1.val))
    (memOpen : ma.Carries st.epoch.val st'.epoch.val R'.mem) :
    CohAtP P Zn R' hv cm ma vn pin lits (ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  simp only [↓reduceIte] at h
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
  simp only [decide_eq_true_eq, ↓reduceIte] at h
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  -- CMP-OPERANDS: both operands are terms
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if b1 = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
  split at h
  swap
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  rename_i hb1
  subst hb1
  obtain ⟨carry, hcar, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st3, hst3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st4, hst4, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -, -, -⟩ := e
  -- the resolution, then the writes
  have g2 := applyWrites_grows R hw
  have fa2 : Facts ar2 := fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st2)) g2 fa2
  have ch := chain_resolveAll (lits := lits) R hr
  have nv := nnv.split (wArena_prefix ch.1.1.1) (wArena_prefix g2.1)
  have c1 := ch.2.2 fa1 nv.1 hP c
  -- STATE-IN-ARENA after the writes: an accepted `apply_writes` keeps it (`SubstBound`)
  have ia2 : InArena (ar2, st2) :=
    BeamcProofs.CertCheck.SubstBound.applyWrites_inArena R ⟨c1.1, c1.2.1, c1.2.2.1⟩ fa2.2.2.1 fa2.1 hw
  have c2 := cohAtP_write' hP R _ hw c1 fa2 nv.2 ia2
    (fun E ρ φ hc hp => eff ar1 st1 ⟨a, ar1, st1, hr, rfl, rfl⟩ E ρ φ hc hp)
    (swf.mono (wArena_prefix ch.1.1.1)) (fun _ => CmpAt.step (a := (ar, st)) (b := (ar1, st1)) ch.1 cmp)
  have c3 : CohAtP P Zn { R' with mem := R.mem } hv cm ma vn pin lits (ar2, st2) :=
    cohAtP_regs c2 (fun r x hx => callReads_held (regs1 _ _ _ _ _ hr hw r x hx)) rfl rfl
  have hepoch : st2.epoch = st.epoch := by
    rw [WalkEpoch.applyWrites_epoch R hw, WalkEpoch.step_epoch ch.1]
  obtain ⟨Tnk, hTnk, hst3_eq⟩ := FinishBarrier.name_known_shape hst3
  obtain ⟨ie, ve, hie, hve, hst4_eq⟩ := FinishBarrier.new_epoch_eq hst4
  have heq4 : ({ st4 with mem := carry, mem_facts := alloc.vec.Vec.len carry } : MState) =
      { { st2 with flags := ssa_sym.sym.NONE } with
        terms := Tnk, mem := carry, epoch := ie, epoch_regs := ve,
        heap0 := ssa_sym.sym.NONE, room := 0#i64, mem_facts := alloc.vec.Vec.len carry,
        ctx_rem_bounds := alloc.vec.Vec.new _ } := by
    rw [hst4_eq, hst3_eq]
  rw [heq4] at sia ⊢
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c3
  have car := frameCarry_spec hcar
  have hold : ∀ e ∈ carry.val, R'.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
    intro e he
    obtain ⟨k, hk, hke, apart⟩ := car e he
    have hcF : Coh Zn { R' with mem := R.mem } ar2 { st2 with flags := ssa_sym.sym.NONE } E ρ φ :=
      ⟨hc.pv, hc.fv, ⟨hc.hm.regs, fun hne => absurd none_val hne, hc.hm.mem, hc.hm.facts, hc.hm.view⟩,
        hc.noOvf, hc.small, hc.mem8,
        hc.region.extend rfl rfl rb (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hc.memSpCtx⟩
    rw [kept _ _ _ _ _ _ hr hw hcar E ρ φ hc hp e he]
    exact carried_holds hcF ⟨k, hk, hke, apart⟩
  have mem8 : ∀ e ∈ carry.val, e.2.1 = 8#u8 := by
    intro e he
    obtain ⟨k, hk, rfl, -⟩ := car e he
    exact hc.mem8 _ (List.getElem_mem hk)
  have memOpen' : ma.Carries st2.epoch.val ie.val R'.mem := by
    have : ie = st4.epoch := by rw [hst4_eq]
    rw [hepoch, this]; exact memOpen
  have memAt : E.memAt ie.val = some R'.mem := by rw [ema]; exact memOpen'.1
  have viewAt : E.view = E.memAt.view ie.val :=
    hc.hm.view.trans (by rw [ema]; exact memOpen'.2.symm)
  have hc' : Coh Zn R' ar2 { { st2 with flags := ssa_sym.sym.NONE } with
      terms := Tnk, mem := carry, epoch := ie, epoch_regs := ve, heap0 := ssa_sym.sym.NONE, room := 0#i64,
      mem_facts := alloc.vec.Vec.len carry, ctx_rem_bounds := alloc.vec.Vec.new _ } E ρ φ := by
    refine ⟨hc.pv, hc.fv, ⟨fun r x hx => hc.hm.regs r x hx,
      fun hne => absurd none_val hne, ⟨R'.mem, memAt, ?_⟩, ⟨by simp [alloc.vec.Vec.len], fun M hM j hj _ => ?_⟩, viewAt⟩,
      hc.noOvf, hc.small, mem8, ?_, fun x b off0 hx hbo hbc => by
        obtain ⟨k, hk, hke, -⟩ := car x hx
        exact hc.memSpCtx x b off0 (hke ▸ List.getElem_mem hk) hbo hbc⟩
    · exact (BeamcProofs.CertCheck.MemReadSem.applyWrites_facts (ρ := fun y : U32 => ρ y.val)
        R'.mem carry.val hold).symm
    · rw [memAt] at hM; cases hM
      exact hold _ (List.getElem_mem hj)
    · obtain ⟨hs, hx, -, ht, hnc⟩ := hc.region
      refine ⟨hs, hx, fun b k w _ hh => ?_, fun b k w hw tw => ?_, hnc⟩
      · obtain ⟨-, hr, -⟩ := hh
        exact absurd hr (by show ¬ (0#i64 > 0#i64); decide)
      · have tw0 : Region.TermWord b k w { st2 with flags := ssa_sym.sym.NONE } :=
          FinishBarrier.name_known_termWord hst3 (by
            rw [hst3_eq]; exact ⟨tw.1, tw.2.1, tw.2.2⟩)
        exact ht b k w hw ⟨tw0.1, tw0.2.1, tw0.2.2⟩
  have cov : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 { { st2 with flags := ssa_sym.sym.NONE } with
      terms := Tnk, mem := carry, epoch := ie, epoch_regs := ve, heap0 := ssa_sym.sym.NONE, room := 0#i64,
      mem_facts := alloc.vec.Vec.len carry, ctx_rem_bounds := alloc.vec.Vec.new _ } := by
    intro x hx
    rcases hx with hx | ⟨hne, -⟩
    · rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, h1⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
      · exact cv _ (.inl (.inl ⟨e, he, rfl⟩))
      · obtain ⟨k, hk, rfl, -⟩ := car e he
        exact cv _ (.inl (.inr (.inl ⟨_, List.getElem_mem hk, h1⟩)))
      · exact cv _ (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
      · have he' : e ∈ st2.regs.val := by
          have : e ∈ ve.val := he
          rwa [hve, hst3_eq] at this
        exact cv _ (.inl (.inl ⟨e, he', rfl⟩))
      · rcases hTnk t ht with ht0 | ⟨e, he, rfl⟩ | ⟨c0, hc0, rfl⟩
        · exact cv _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht0, rfl⟩)))))
        · exact cv _ (.inl (.inl ⟨e, he, rfl⟩))
        · exact cv _ (.inl (.inr (.inl ⟨c0, hc0, .inr rfl⟩)))
    · exact absurd rfl hne
  exact ⟨sia.1, sia.2.1, sia.2.2, lb, E, ρ, φ, hc', opq, cov, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩

/-- `cohAtP_bifcmp` at `True`. Its `eff` cannot hold at a real step (EFF-ENV-FIXED). -/
theorem cohAt_bifcmp (R R' : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (eff : ∀ {Zn} A S, (∃ a A0 S0, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) =
        ok (a, A0, S0) ∧ A = A0 ∧ S = S0) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ →
      StepEffect (wArena A) E R (callReads (alloc.vec.Vec.deref stp.writes).val R (R'))
        (alloc.vec.Vec.deref stp.writes).val)
    (regs1 : ∀ a A0 S0 A S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      ∀ r x, RegHolds S r x → ¬ WritesReg (alloc.vec.Vec.deref stp.writes).val r →
        (R').reg r = R.reg r)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes)) (cmp : CmpAt cm R st)
    (kept : ∀ a A0 S0 A S carry,
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      certcheck_mach.noncollect_frame_carry A { S with flags := ssa_sym.sym.NONE }
        mach_verify.segprod.B_BIFCMP (alloc.vec.Vec.deref args) = ok carry →
      ∀ E ρ φ, Coh Zn { R' with mem := R.mem } A S E ρ φ → ∀ e ∈ carry.val,
        R'.mem.read64 (ρ e.1.val) = R.mem.read64 (ρ e.1.val))
    (memOpen : ma.Carries st.epoch.val st'.epoch.val R'.mem) :
    CohAt Zn R' hv cm ma vn pin lits (ar', st') :=
  (cohAtP_bifcmp frameStable_true R R' s choices stp h hstp hk c.toP fa sia nnv nobad
    (fun A S h E ρ φ hc _ => eff A S h E ρ φ hc) regs1 swf cmp
    (fun a A0 S0 A S carry hr hw hcar E ρ φ hc _ => kept a A0 S0 A S carry hr hw hcar E ρ φ hc)
    memOpen).toCohAt

end BeamcProofs.CertCheck.BifCmpWalk
