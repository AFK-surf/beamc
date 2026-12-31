import BeamcProofs.RouteB.Checker.AllocMem
import BeamcProofs.CertCheck.MemReadSem
import BeamcProofs.CertCheck.PathValBridge
import BeamcProofs.Opt.EscapeLoop

/-! # `alloc_at` is sound (W-ALLOC-SOUND, the checker half)

`alloc_at ar ps h o want` answers `true` only when every word `k` of the object at `h + o` is written
by exactly one epoch write, an aligned 8-byte write of `want[k]`, and every later write is 8 bytes
apart from it (same base: outside the object or another word; another base: `disjoint`). Then the
path memory reads `want[k]` there (`alloc_at_reads`).
-/

namespace BeamcProofs.RouteB.Checker.AllocAt

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.AddSound (SumVal prefix_getElem?)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev Write := Std.U32 × Std.U8 × Std.U32

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-! ## Reading the arena of a prefix -/

theorem vec_index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq, h]

theorem vec_index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    i.val < v.val.length ∧ v.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ h
  exact ⟨hi, List.getElem?_eq_getElem hi⟩

theorem slice_some {α} {s : Slice α} {i : Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    rw [Result.ok_injective h]

theorem get_prefix {ar arC : Arena} {x : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Arena.get ar x = ok n) (p : ar.nodes.val <+: arC.nodes.val) :
    ssa_sym.sym.Arena.get arC x = ok n := by
  unfold ssa_sym.sym.Arena.get at h ⊢
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi]
  obtain ⟨-, hs⟩ := vec_index_some h
  simp only [bind_ok]
  exact vec_index_of (prefix_getElem? p hs)

/-- `base_off` reads two nodes, so an extension answers the same. -/
theorem base_off_prefix {ar arC : Arena} {a : Std.U32} {r : Std.U32 × Std.I64}
    (h : certcheck_mach.base_off ar a = ok r) (p : ar.nodes.val <+: arC.nodes.val) :
    certcheck_mach.base_off arC a = ok r := by
  unfold certcheck_mach.base_off at h ⊢
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [get_prefix hn p]
  try simp only [bind_ok]
  cases n <;> try exact h
  all_goals
    dsimp only at h ⊢
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [get_prefix hn1 p]
    simpa only [bind_ok] using h

/-! ## The first write into the object (`alloc_at_loop0`) -/

/-- Write `x` lands in the object `[0, size)` (offsets from `h + o`), by `alloc_at`'s test. -/
def InObj (ar : Arena) (h : Std.U32) (o size : Std.I64) (x : Write) : Prop :=
  ∃ arX off0, ar.nodes.val <+: arX.nodes.val ∧ certcheck_mach.base_off arX x.1 = ok (h, off0) ∧
    core.num.I64.saturating_add (core.num.I64.wrapping_sub off0 o) (UScalar.hcast .I64 x.2.1) > 0#i64 ∧
    core.num.I64.wrapping_sub off0 o < size

/-- **`first` is at or before every write into the object.** -/
theorem loop0_first {ar : Arena} {ws : alloc.vec.Vec Write} {h : Std.U32} {o size : Std.I64}
    {first : Std.Usize}
    (run : certcheck_mach.path_check.alloc_at_loop0 ar ws h o size (alloc.vec.Vec.len ws) 0#usize
      = ok first) :
    first.val ≤ ws.val.length ∧
      ∀ j (hj : j < ws.val.length), InObj ar h o size ws.val[j] → first.val ≤ j := by
  unfold certcheck_mach.path_check.alloc_at_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.Usize × Std.Usize) => x.1.val ≤ ws.val.length ∧
      ∀ j (hj : j < ws.val.length), j < x.2.val → InObj ar h o size ws.val[j] → x.1.val ≤ j)
    (fun (y : Std.Usize) => y.val ≤ ws.val.length ∧
      ∀ j (hj : j < ws.val.length), InObj ar h o size ws.val[j] → y.val ≤ j)
    ?_ ?_ _ _ ?_ run
  · rintro ⟨f, i⟩ ⟨f', i'⟩ ⟨hf, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      obtain ⟨⟨a, w, val⟩, hix, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hil, hget⟩ := vec_index_some hix
      obtain ⟨⟨b, off0⟩, hbo, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨f1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi2v : i2.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [hi2] at this; simpa using this.2.1
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hle : f1.val ≤ f.val ∧ (InObj ar h o size (a, w, val) → f1.val ≤ i.val) := by
        split at hf1
        · rename_i hb
          subst hb
          try simp only [lift, bind_ok] at hf1
          split at hf1
          · rename_i hpos
            split at hf1
            · rename_i hsz
              split at hf1
              · rename_i hif; okc hf1; exact ⟨le_of_lt hif, fun _ => le_rfl⟩
              · rename_i hif; okc hf1; exact ⟨le_rfl, fun _ => by simpa using hif⟩
            · rename_i hsz; okc hf1
              refine ⟨le_rfl, fun ⟨arX, off0', px, hbo', _, hsz'⟩ => ?_⟩
              rw [base_off_prefix hbo px] at hbo'; okc hbo'; exact absurd hsz' hsz
          · rename_i hpos; okc hf1
            refine ⟨le_rfl, fun ⟨arX, off0', px, hbo', hpos', _⟩ => ?_⟩
            rw [base_off_prefix hbo px] at hbo'; okc hbo'; exact absurd hpos' hpos
        · rename_i hb; okc hf1
          refine ⟨le_rfl, fun ⟨arX, off0', px, hbo', _⟩ => ?_⟩
          rw [base_off_prefix hbo px] at hbo'; okc hbo'; exact absurd rfl hb
      refine ⟨le_trans hle.1 hf, fun j hj hji hin => ?_⟩
      dsimp only at hji
      rcases Nat.lt_or_ge j i.val with hlt' | hge
      · exact le_trans hle.1 (inv j hj hlt' hin)
      · have e : j = i.val := by omega
        subst e
        have : ws.val[i.val] = (a, w, val) := by
          rw [List.getElem?_eq_some_iff] at hget; exact hget.2
        rw [this] at hin
        exact hle.2 hin
    · okc step
  · rintro ⟨f, i⟩ y ⟨hf, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · rename_i hge
      okc step
      refine ⟨hf, fun j hj hin => inv j hj ?_ hin⟩
      have : ws.val.length ≤ i.val := by
        have := hge; simp only [alloc.vec.Vec.len, not_lt] at this; scalar_tac
      show j < i.val
      omega
  · exact ⟨by simp [alloc.vec.Vec.len], fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-! ## Every word seen (`alloc_at_loop2`) -/

theorem loop2_all {n : Std.Usize} {seen : alloc.vec.Vec Bool} {ok0 : Bool}
    (run : certcheck_mach.path_check.alloc_at_loop2 n seen ok0 0#usize = ok true) :
    ok0 = true ∧ ∀ k (hk : k < n.val), seen.val[k]? = some true := by
  unfold certcheck_mach.path_check.alloc_at_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Bool × Std.Usize) => x.2.val ≤ n.val ∧
      (x.1 = true → ok0 = true ∧ ∀ k, k < x.2.val → seen.val[k]? = some true))
    (fun (y : Bool) => y = true → ok0 = true ∧ ∀ k (hk : k < n.val), seen.val[k]? = some true)
    ?_ ?_ _ _ ?_ run rfl
  · rintro ⟨okc', k⟩ ⟨ok', k'⟩ ⟨hk, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop2.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · rename_i hok
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
        have hk1v : k1.val = k.val + 1 := by
          have := UScalar.add_equiv k 1#usize; rw [hk1] at this; simpa using this.2.1
        obtain ⟨-, hs⟩ := vec_index_some hb
        have hlt' : k.val < n.val := hlt
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨by dsimp only; omega, fun hb' => ?_⟩
        dsimp only at hb'
        obtain ⟨h0, hprev⟩ := inv hok
        refine ⟨h0, fun j hj => ?_⟩
        dsimp only at hj
        rcases Nat.lt_or_ge j k.val with hl | hg
        · exact hprev j hl
        · have : j = k.val := by omega
          subst this; rw [hs, hb']
      · okc step
    · okc step
  · rintro ⟨okc', k⟩ y ⟨hk, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop2.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · rename_i hok; okc step; intro e; exact absurd e hok
    · rename_i hge
      okc step
      intro e
      obtain ⟨h0, hall⟩ := inv e
      refine ⟨h0, fun j hj => hall j ?_⟩
      have : n.val ≤ k.val := by
        have := hge; simp only [not_lt] at this; scalar_tac
      show j < k.val
      omega
  · exact ⟨by simp, fun e => ⟨e, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩

/-! ## Writes on another base (`alloc_at_loop1_loop0`) -/

/-- The address of word `k` of the object at `h + o`. -/
def wordAddr (ρ : Nat → BitVec 64) (h : Std.U32) (o : Std.I64) (k : Nat) : BitVec 64 :=
  ρ h.val + o.bv + BitVec.ofNat 64 (8 * k)

/-- `MemReadSem.AddrVal` of a prefix of a `SumVal` arena. -/
theorem addrVal_of_sumVal {ρ : Nat → BitVec 64} {ar T : Arena} (hv : SumVal ρ T)
    (p : ar.nodes.val <+: T.nodes.val) :
    BeamcProofs.CertCheck.MemReadSem.AddrVal (fun x => ρ x.val) ar where
  add i b k c hi hk := by
    show ρ i.val = ρ b.val + c.bv
    rw [hv.add _ _ _ (prefix_getElem? p hi), hv.imm _ _ (prefix_getElem? p hk)]
  sub i b k c hi hk := by
    show ρ i.val = ρ b.val - c.bv
    rw [hv.sub _ _ _ (prefix_getElem? p hi), hv.imm _ _ (prefix_getElem? p hk)]

theorem mul_val64 {x y z : Std.U64} (h : x * y = ok z) : z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at e
  simpa using e.2.1

/-- What `alloc_apart_ctx` establishes when it accepts a write: an 8-byte write at `Ctx + ka`
with `ctx_real_offset ka = ok true`. -/
theorem alloc_apart_ctx_sound {ar : Arena} {a : Std.U32} {w : Std.U8}
    (h : certcheck_mach.path_check.alloc_apart_ctx ar a w = ok true) :
    w = 8#u8 ∧ ∃ ba ka, certcheck_mach.base_off ar a = ok (ba, ka) ∧
      ssa_sym.sym.Arena.get ar ba = ok BeamcCore.Opt.ssa_sym.sym.Node.Ctx ∧
      certcheck_mach.ctx_real_offset ka = ok true := by
  unfold certcheck_mach.path_check.alloc_apart_ctx at h
  obtain ⟨⟨ba, ka⟩, hbo, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hw8
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    cases n <;> simp only [bind_ok, ite_true, ite_false, Result.ok.injEq, Bool.false_eq_true] at h
    exact ⟨hw8, ba, ka, hbo, hn, h⟩
  · exact absurd (Result.ok_injective h) (by decide)

theorem alloc_apart_ctx_prefix {ar arC : Arena} {a : Std.U32} {w : Std.U8}
    (h : certcheck_mach.path_check.alloc_apart_ctx ar a w = ok true)
    (p : ar.nodes.val <+: arC.nodes.val) :
    certcheck_mach.path_check.alloc_apart_ctx arC a w = ok true := by
  obtain ⟨hw8, ba, ka, hbo, hn, hc⟩ := alloc_apart_ctx_sound h
  subst hw8
  unfold certcheck_mach.path_check.alloc_apart_ctx
  rw [base_off_prefix hbo p, bind_ok]
  show (if (8#u8 : Std.U8) = 8#u8 then _ else _) = ok true
  rw [if_pos rfl, get_prefix hn p, bind_ok]
  simpa only [bind_ok, ite_true] using hc

/-- What `alloc_apart_stack` establishes when it accepts a write: an 8-byte write at
`SpEntry + ka` with `stack_lo > 0`, `ka >= -min(stack_lo, STACK_GUARD + 16)`, `ka + 8 <= 0`,
and `ka + 8 <= stack_hi`. -/
theorem alloc_apart_stack_sound {ar : Arena} {a : Std.U32} {w : Std.U8}
    {stack_lo stack_hi : Std.I64}
    (h : certcheck_mach.path_check.alloc_apart_stack ar a w stack_lo stack_hi = ok true) :
    w = 8#u8 ∧ ∃ ba ka, certcheck_mach.base_off ar a = ok (ba, ka) ∧
      ssa_sym.sym.Arena.get ar ba = ok BeamcCore.Opt.ssa_sym.sym.Node.SpEntry ∧
      ∃ guard lo nl, (UScalar.hcast .I64 mach_verify.cert.STACK_GUARD + 16#i64) = ok guard ∧
        lo = (if stack_lo < guard then stack_lo else guard) ∧
        (-. lo) = ok nl ∧
        stack_lo > 0#i64 ∧
        ka >= nl ∧
        core.num.I64.saturating_add ka 8#i64 <= 0#i64 ∧
        core.num.I64.saturating_add ka 8#i64 <= stack_hi := by
  unfold certcheck_mach.path_check.alloc_apart_stack at h
  obtain ⟨⟨ba, ka⟩, hbo, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨guard, hguard, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lo, hlo, h⟩ := (bind_eq_ok _ _ _).mp h
  have hlo' : lo = (if stack_lo < guard then stack_lo else guard) := by
    split at hlo <;> simp_all
  split at h
  · rename_i hw8
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    cases n <;> simp only [bind_ok, ite_true, ite_false, Result.ok.injEq, Bool.false_eq_true] at h
    split at h
    · rename_i hsl
      obtain ⟨nl, hnl, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hge
        split at h
        · rename_i hend0
          simp only [Result.ok.injEq, decide_eq_true_eq] at h
          subst hw8
          have heq8 : UScalar.hcast IScalarTy.I64 8#u8 = 8#i64 := by decide
          exact ⟨rfl, ba, ka, hbo, hn, guard, lo, nl, hguard, hlo', hnl, hsl, hge,
            by simpa [heq8] using hend0, by simpa [heq8] using h⟩
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem alloc_apart_stack_prefix {ar arC : Arena} {a : Std.U32} {w : Std.U8}
    {stack_lo stack_hi : Std.I64}
    (h : certcheck_mach.path_check.alloc_apart_stack ar a w stack_lo stack_hi = ok true)
    (p : ar.nodes.val <+: arC.nodes.val) :
    certcheck_mach.path_check.alloc_apart_stack arC a w stack_lo stack_hi = ok true := by
  obtain ⟨hw8, ba, ka, hbo, hn, guard, lo, nl, hguard, hlo, hnl, hsl, hge, hend0, hendh⟩ :=
    alloc_apart_stack_sound h
  subst hw8
  unfold certcheck_mach.path_check.alloc_apart_stack
  refine (bind_eq_ok _ _ _).mpr ⟨(ba, ka), base_off_prefix hbo p, ?_⟩
  simp only [lift, bind_ok]
  refine (bind_eq_ok _ _ _).mpr ⟨guard, hguard, ?_⟩
  have hlo' : (if stack_lo < guard then (ok stack_lo : Result Std.I64) else ok guard) = ok lo := by
    rw [hlo]; by_cases hlt : stack_lo < guard <;> simp [hlt]
  refine (bind_eq_ok _ _ _).mpr ⟨lo, hlo', ?_⟩
  have heq8 : UScalar.hcast IScalarTy.I64 8#u8 = 8#i64 := by decide
  simp only [lift, bind_ok, heq8, eq_self, ite_true]
  refine (bind_eq_ok _ _ _).mpr ⟨BeamcCore.Opt.ssa_sym.sym.Node.SpEntry, get_prefix hn p, ?_⟩
  simp only [bind_ok, eq_self, ite_true]
  rw [if_pos hsl]
  refine (bind_eq_ok _ _ _).mpr ⟨nl, hnl, ?_⟩
  rw [if_pos hge, if_pos hend0]
  exact congrArg ok (decide_eq_true hendh)

/-- **Another base**: an accepted check puts the write `(a, w)` apart from every word of the object,
in any `SumVal` extension of the final arena that has not overflowed (using `ctx_ap` where
`alloc_apart_ctx` or `alloc_apart_stack` accepted an 8-byte `RG_CTX`/`RG_STACK` write). -/
theorem loop1_loop0_apart {ρ : Nat → BitVec 64} {arC arC' : Arena} {sLo sHi : Std.I64}
    {h a : Std.U32} {o : Std.I64} {n : Std.Usize} {w : Std.U8} {k0 : Std.Usize} {okr : Bool}
    (run : certcheck_mach.path_check.alloc_at_loop1_loop0 arC sLo sHi h o n true a w k0 = ok (arC', okr)) :
    arC.nodes.val <+: arC'.nodes.val ∧ (arC.overflow = true → arC'.overflow = true) ∧
      (okr = true → ∀ T, SumVal ρ T → arC'.nodes.val <+: T.nodes.val → arC'.overflow = false →
        ((certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
            certcheck_mach.path_check.alloc_apart_stack T a w sLo sHi = ok true) →
          ∀ k, k0.val ≤ k → k < n.val →
            BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
        ∀ k, k0.val ≤ k → k < n.val →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) := by
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0 at run
  refine (BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Bool × Std.Usize) => arC.nodes.val <+: x.1.nodes.val ∧
      (arC.overflow = true → x.1.overflow = true) ∧ k0.val ≤ x.2.2.val ∧
      (x.2.1 = true → ∀ T, SumVal ρ T → x.1.nodes.val <+: T.nodes.val → x.1.overflow = false →
        ((certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
            certcheck_mach.path_check.alloc_apart_stack T a w sLo sHi = ok true) →
          ∀ k, k0.val ≤ k → k < n.val →
            BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
        ∀ k, k0.val ≤ k → k < x.2.2.val →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8))
    (fun (y : Arena × Bool) => arC.nodes.val <+: y.1.nodes.val ∧
      (arC.overflow = true → y.1.overflow = true) ∧
      (y.2 = true → ∀ T, SumVal ρ T → y.1.nodes.val <+: T.nodes.val → y.1.overflow = false →
        ((certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
            certcheck_mach.path_check.alloc_apart_stack T a w sLo sHi = ok true) →
          ∀ k, k0.val ≤ k → k < n.val →
            BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
        ∀ k, k0.val ≤ k → k < n.val →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8))
    ?_ ?_ _ _ ?_ run)
  · rintro ⟨arX, okX, k⟩ ⟨arY, okY, k'⟩ ⟨p0, s0, hk0, inv⟩ step
    dsimp only at p0 s0 hk0 inv
    unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · rename_i hok
        simp only [lift, bind_ok] at step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨kk, ar1⟩, himm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨wa, ar2⟩, hadd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, hdis, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ok2, hok2_eq, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
        have hk1v : k1.val = k.val + 1 := by
          have := UScalar.add_equiv k 1#usize; rw [hk1] at this; simpa using this.2.1
        have hi2v : i2.val = 8 * k.val := by
          rw [mul_val64 hi2]
          have hk64 : k.val < 2 ^ 64 := by
            have hb := k.bv.isLt
            have hn : System.Platform.numBits ≤ 64 := by
              rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
            have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by simpa using hn)
            exact lt_of_lt_of_le hb this
          have hk64' : k.val < 18446744073709551616 := hk64
          simp [UScalar.cast_val_eq, hk64']
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        obtain ⟨pi, si⟩ := BeamcProofs.CertCheck.AddSound.imm_grow himm
        have ha := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd
        refine ⟨(p0.trans pi).trans ha.1, fun e => ha.2.1 (si (s0 e)), by dsimp only; omega, fun hok2 T hv hT ho hctx => ?_⟩
        intro j hj0 hj
        dsimp only at hj
        have ho2 : ar2.overflow = false := ho
        rcases Nat.lt_or_ge j k.val with hl | hg
        · exact inv hok T hv (ha.1.trans hT |> pi.trans) (by
            cases hx : arX.overflow
            · rfl
            · exact absurd (ha.2.1 (si hx)) (by rw [ho2]; simp)) hctx j hj0 hl
        · have hj' : j = k.val := by omega
          subst hj'
          cases hb : b with
          | true =>
            have hwa := ha.2.2 T hv hT ho2
            obtain ⟨hkk, -, ho1, -⟩ := BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) himm
              (ha.1.trans hT) (by
                cases hx : ar1.overflow
                · rfl
                · exact absurd (ha.2.1 hx) (by rw [ho2]; simp)) hv
            have hd := BeamcProofs.CertCheck.MemReadSem.disjoint_sound
              (addrVal_of_sumVal hv hT) (by rw [hb] at hdis; exact hdis)
            have hd' : BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (ρ wa.val) 8 := by
              simpa using hd
            have hi2b : i2.bv = BitVec.ofNat 64 (8 * k.val) := by
              apply BitVec.eq_of_toNat_eq
              have hlt : i2.bv.toNat < 2 ^ 64 := i2.bv.isLt
              have e2 : i2.bv.toNat = 8 * k.val := hi2v
              show i2.bv.toNat = (8 * k.val) % 2 ^ 64
              omega
            have hob : (IScalar.hcast .U64 o).bv = o.bv := (IScalar.hcast_bv_eq .U64 o).trans (by simp)
            have haddr : ρ wa.val = wordAddr ρ h o k.val := by
              rw [hwa, hkk]
              simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, if_false, wordAddr,
                core.num.U64.wrapping_add_bv_eq, hob, hi2b, BitVec.add_assoc]
            rw [← haddr]; exact hd'
          | false =>
            simp only [hb, Bool.false_eq_true, if_false] at hok2_eq
            have hok2' : ok2 = true := hok2
            rw [hok2'] at hok2_eq
            obtain ⟨b1, hb1_eq, hok2_eq⟩ := (bind_eq_ok _ _ _).mp hok2_eq
            cases hb1 : b1 with
            | true =>
              rw [hb1] at hb1_eq
              exact hctx (Or.inl (alloc_apart_ctx_prefix hb1_eq hT)) k.val hk0 hlt
            | false =>
              simp only [hb1, Bool.false_eq_true, if_false] at hok2_eq
              exact hctx (Or.inr (alloc_apart_stack_prefix hok2_eq hT)) k.val hk0 hlt
      · simp only [Result.ok.injEq] at step; cases step
    · simp only [Result.ok.injEq] at step; cases step
  · rintro ⟨arX, okX, k⟩ y ⟨p0, s0, hk0, inv⟩ step
    dsimp only at p0 s0 hk0 inv
    unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rename_i hok
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e; subst e
        exact ⟨p0, s0, fun h' => absurd h' hok⟩
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e; subst e
      refine ⟨p0, s0, fun h' T hv hT ho hctx j hj0 hj => inv h' T hv hT ho hctx j hj0 ?_⟩
      have : n.val ≤ k.val := by have := hge; simp only [not_lt] at this; scalar_tac
      show j < k.val
      omega
  · exact ⟨List.prefix_refl _, id, le_rfl, fun _ _ _ _ _ _ j hj0 hj => absurd (show j < k0.val from hj) (by omega)⟩

/-! ## The main scan (`alloc_at_loop1`) -/

/-- Two addresses are 8 bytes apart both ways. -/
def Apart (A X : BitVec 64) : Prop := 8 ≤ (A - X).toNat ∧ 8 ≤ (X - A).toNat

/-- What the scan has established up to write `i`, for the words it has seen. -/
def Seen (ρ : Nat → BitVec 64) (ws : List Write) (h : Std.U32) (o : Std.I64) (want : List Std.U32)
    (first : Nat) (seen : List Bool) (i : Nat) : Prop :=
  ∀ k (hk : k < want.length), seen[k]? = some true →
    ∃ j, ∃ (hj : j < ws.length), j < i ∧ first ≤ j ∧ ρ ws[j].1.val = wordAddr ρ h o k ∧
      ρ ws[j].2.2.val = ρ want[k].val ∧
      ∀ j' (hj' : j' < ws.length), j < j' → j' < i → Apart (wordAddr ρ h o k) (ρ ws[j'].1.val)

/-- A new write apart from every seen word keeps `Seen`. -/
theorem Seen.step_apart {ρ : Nat → BitVec 64} {ws : List Write} {h : Std.U32} {o : Std.I64}
    {want : List Std.U32} {first : Nat} {seen : List Bool} {i : Nat} (hs : Seen ρ ws h o want first seen i)
    (hi : i < ws.length)
    (ap : ∀ k (hk : k < want.length), seen[k]? = some true → (∃ j, j < i ∧ first ≤ j) →
      Apart (wordAddr ρ h o k) (ρ ws[i].1.val)) :
    Seen ρ ws h o want first seen (i + 1) := by
  intro k hk hsk
  obtain ⟨j, hj, hji, hfj, ha, hv, later⟩ := hs k hk hsk
  refine ⟨j, hj, by omega, hfj, ha, hv, fun j' hj' hjj' hj'i => ?_⟩
  rcases Nat.lt_or_ge j' i with hl | hg
  · exact later j' hj' hjj' hl
  · have : j' = i := by omega
    subst this
    exact ap k hk hsk ⟨j, hji, hfj⟩

/-! ### Scalar facts the scan uses -/

theorem sat_add_val (x y : Std.I64) :
    (core.num.I64.saturating_add x y).val = max (-2 ^ 63) (min (2 ^ 63 - 1) (x.val + y.val)) := by
  show (BitVec.ofInt 64 (max (IScalar.min .I64) (min (IScalar.max .I64) (x.val + y.val)))).toInt = _
  rw [BitVec.toInt_ofInt]
  have e1 : IScalar.min IScalarTy.I64 = -2 ^ 63 := by simp [IScalar.min, IScalarTy.numBits, I64.min, I64.numBits]
  have e2 : IScalar.max IScalarTy.I64 = 2 ^ 63 - 1 := by simp [IScalar.max, IScalarTy.numBits, I64.max, I64.numBits]
  rw [e1, e2]
  apply Int.bmod_eq_of_le <;> omega

theorem u8_i64_val (c : Std.U8) : (UScalar.hcast .I64 c).val = (c.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have bound := c.hBounds
  apply Int.bmod_eq_of_le <;> simp at * <;> omega

/-- The object's offset as the write's address: `ρ a = B + off0` is `B + ((off0 - o) + o)`. -/
theorem addr_split (B : BitVec 64) (o off0 : Std.I64) :
    B + off0.bv = B + ((core.num.I64.wrapping_sub off0 o).bv + o.bv) := by
  rw [core.num.I64.wrapping_sub_bv_eq]; bv_omega

/-- A same-base write outside the object (`off ≤ -8` or `off ≥ 8n`) is apart from every word. -/
theorem out_apart (B : BitVec 64) (o off : Std.I64) (n k : Nat) (hk : k < n) (hsmall : 8 * n + 8 ≤ 2 ^ 63)
    (hout : off.val ≤ -8 ∨ 8 * n ≤ off.val) :
    Apart (B + o.bv + BitVec.ofNat 64 (8 * k)) (B + (off.bv + o.bv)) := by
  have := BeamcProofs.RouteB.Checker.AllocMem.word_apart B o.bv off.bv k (by omega) (by
    have hb := off.bv.isLt
    rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat off with ⟨h0, h0', ht⟩ | ⟨h0, h0', ht⟩ <;>
      rcases hout with h1 | h1
    · exfalso; omega
    · right; left; constructor <;> omega
    · left; constructor <;> omega
    · exfalso; omega)
  exact this

/-- A same-base write of word `k'` (`off = 8k'`) is apart from word `k ≠ k'`. -/
theorem word_word_apart (B : BitVec 64) (o off : Std.I64) (n k k' : Nat) (hk : k < n) (hk' : k' < n)
    (hne : k ≠ k') (hsmall : 8 * n + 8 ≤ 2 ^ 63) (hoff : off.val = 8 * k') :
    Apart (B + o.bv + BitVec.ofNat 64 (8 * k)) (B + (off.bv + o.bv)) := by
  have := BeamcProofs.RouteB.Checker.AllocMem.word_apart B o.bv off.bv k (by omega) (by
    have hb := off.bv.isLt
    rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat off with ⟨h0, h0', ht⟩ | ⟨h0, h0', ht⟩
    · rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · right; left; constructor <;> omega
      · right; right; omega
    · omega)
  exact this

/-- The write of word `k` (`off = 8k`) is at word `k`. -/
theorem word_addr_eq (B : BitVec 64) (o off : Std.I64) (k : Nat) (hsmall : 8 * k < 2 ^ 63)
    (hoff : off.val = 8 * k) :
    B + (off.bv + o.bv) = B + o.bv + BitVec.ofNat 64 (8 * k) := by
  have hb : off.bv = BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat off with ⟨h0, h0', ht⟩ | ⟨h0, h0', ht⟩
    · show off.bv.toNat = (8 * k) % 2 ^ 64; omega
    · omega
  rw [hb]; bv_omega

theorem i64_div8 {x z : Std.I64} (h : x / 8#i64 = ok z) (h0 : 0 ≤ x.val) : z.val = x.val / 8 := by
  have hy : (8#i64).val ≠ 0 := by first | decide | simp
  obtain ⟨z', hz', hv⟩ := IScalar.div_spec (x := x) hy (by
    intro hc; have := hc.2; revert this; first | decide | simp)
  rw [h] at hz'
  cases Result.ok_injective hz'
  rw [hv]
  have l8 : (8#i64).val = 8 := by first | rfl | decide | simp
  rw [l8]
  first | exact Int.tdiv_eq_ediv_of_nonneg h0 | exact Int.tdiv_eq_ediv h0 (by omega) | omega

theorem i64_mod8 {x z : Std.I64} (h : x % 8#i64 = ok z) (h0 : 0 ≤ x.val) : z.val = x.val % 8 := by
  have hy : (8#i64).val ≠ 0 := by first | decide | simp
  have hs := IScalar.rem_spec x hy
  rw [h] at hs
  have hv : z.val = Int.tmod x.val (8#i64).val := by simpa using hs
  rw [hv]
  have l8 : (8#i64).val = 8 := by first | rfl | decide | simp
  rw [l8]
  first | exact Int.tmod_eq_emod_of_nonneg h0 | exact Int.tmod_eq_emod h0 (by omega) | omega

theorem i64_usize (x : Std.I64) (m : Std.Usize) (h0 : 0 ≤ x.val) (h1 : x.val < m.val) :
    (IScalar.hcast .Usize x).val = x.val.toNat := by
  have hb : (IScalar.hcast .Usize x).bv = x.bv.signExtend _ := IScalar.hcast_bv_eq .Usize x
  show (IScalar.hcast .Usize x).bv.toNat = _
  rw [hb]
  have hm := m.bv.isLt
  have hmv : (m.val : Int) = (m.bv.toNat : Int) := rfl
  rcases BeamcProofs.RouteB.Checker.AllocMem.i64_toNat x with ⟨_, hx63, ht⟩ | ⟨hn, _, _⟩
  · rw [BitVec.toNat_signExtend]
    have hmsb : x.bv.msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp only [hmsb]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] at hm ⊢ <;> omega
  · omega

/-! ### The scan's step -/

/-- The scan's invariant at `(arC, seen, ok, i)`. -/
def L1Inv (ρ : Nat → BitVec 64) (ar : Arena) (ws : List Write) (sLo sHi : Std.I64) (h : Std.U32) (o : Std.I64)
    (want : List Std.U32) (first n : Nat) (x : Arena × alloc.vec.Vec Bool × Bool × Std.Usize) : Prop :=
  ar.nodes.val <+: x.1.nodes.val ∧ (ar.overflow = true → x.1.overflow = true) ∧
    x.2.1.val.length = n ∧ x.2.2.2.val ≤ ws.length ∧
    (x.2.2.1 = true → ∀ T, SumVal ρ T → x.1.nodes.val <+: T.nodes.val → x.1.overflow = false →
      (∀ a w, (certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
          certcheck_mach.path_check.alloc_apart_stack T a w sLo sHi = ok true) →
        ∀ k, k < n →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
      Seen ρ ws h o want first x.2.1.val x.2.2.2.val)

theorem seen_set {seen : List Bool} {k k' : Nat} (hk : k < seen.length)
    (h : (seen.set k true)[k']? = some true) : k' = k ∨ seen[k']? = some true := by
  rw [List.getElem?_set] at h
  split at h
  · left; omega
  · right; exact h

/-- **The scan**: an accepted scan has seen-word facts for its whole write list. -/
theorem loop1_seen {ρ : Nat → BitVec 64} {ar ar1 : Arena} {ws : alloc.vec.Vec Write}
    {sLo sHi : Std.I64} {h : Std.U32}
    {o : Std.I64} {want : Slice Std.U32} {n : Std.Usize} {size : Std.I64} {first : Std.Usize}
    {seen0 seen1 : alloc.vec.Vec Bool} {ok0 : Bool}
    (run : certcheck_mach.path_check.alloc_at_loop1 ar ws sLo sHi h o want n size first seen0 ok0 0#usize
      = ok (ar1, seen1, true))
    (hn : n.val = want.val.length) (hsz : size.val = 8 * n.val) (hsmall : 8 * n.val + 8 ≤ 2 ^ 63)
    (hs0 : seen0.val.length = n.val) (hs0f : ∀ k : Nat, seen0.val[k]? ≠ some true)
    (fmin : ∀ j (hj : j < ws.val.length), InObj ar h o size ws.val[j] → first.val ≤ j)
    (mem8 : ∀ x : Write, x ∈ ws.val → x.2.1 = 8#u8) :
    ar.nodes.val <+: ar1.nodes.val ∧ (ar.overflow = true → ar1.overflow = true) ∧
      ∀ T, SumVal ρ T → ar1.nodes.val <+: T.nodes.val → ar1.overflow = false →
        (∀ a w, (certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
            certcheck_mach.path_check.alloc_apart_stack T a w sLo sHi = ok true) →
          ∀ k, k < n.val →
            BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
        Seen ρ ws.val h o want.val first.val seen1.val ws.val.length := by
  unfold certcheck_mach.path_check.alloc_at_loop1 at run
  refine (fun q => ⟨q.1, q.2.1, q.2.2 rfl⟩) (BeamcProofs.Opt.Escape.loop_success _
    (L1Inv ρ ar ws.val sLo sHi h o want.val first.val n.val)
    (fun (y : Arena × alloc.vec.Vec Bool × Bool) => ar.nodes.val <+: y.1.nodes.val ∧
      (ar.overflow = true → y.1.overflow = true) ∧
      (y.2.2 = true → ∀ T, SumVal ρ T → y.1.nodes.val <+: T.nodes.val → y.1.overflow = false →
        (∀ a w, (certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
            certcheck_mach.path_check.alloc_apart_stack T a w sLo sHi = ok true) →
          ∀ k, k < n.val →
            BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
        Seen ρ ws.val h o want.val first.val y.2.1.val ws.val.length))
    ?_ ?_ _ _ ?_ run)
  · rintro ⟨arX, seen, okX, i⟩ ⟨arY, seenY, okY, i'⟩ ⟨p0, s0, hlen, hi, inv⟩ step
    dsimp only at p0 s0 hlen hi inv
    unfold certcheck_mach.path_check.alloc_at_loop1.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      have hlt' : i.val < ws.val.length := by simpa [alloc.vec.Vec.len] using hlt
      split at step
      · rename_i hok
        obtain ⟨⟨a, w, val⟩, hix, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨-, hget⟩ := vec_index_some hix
        have hwi : ws.val[i.val] = (a, w, val) := by
          rw [List.getElem?_eq_some_iff] at hget; exact hget.2
        have hw8 : w = 8#u8 := by
          have := mem8 _ (List.getElem_mem hlt'); rw [hwi] at this; exact this
        obtain ⟨⟨b, off0⟩, hbo, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        replace step : (if b = h then _ else _) = ok (cont (arY, seenY, okY, i')) := step
        -- the write's address, in any extension of `arX`
        have haddr : ∀ T, SumVal ρ T → arX.nodes.val <+: T.nodes.val →
            ρ a.val = ρ b.val + ((core.num.I64.wrapping_sub off0 o).bv + o.bv) := by
          intro T hv hT
          have := BeamcProofs.CertCheck.MemReadSem.base_off_sound (addrVal_of_sumVal hv hT) hbo
          rw [← addr_split]; exact this
        split at step
        · -- same base
          rename_i hb
          subst b
          obtain ⟨⟨seenN, okN⟩, hso, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i4, hi4, step⟩ := (bind_eq_ok _ _ _).mp step
          have hi4v : i4.val = i.val + 1 := by
            have := UScalar.add_equiv i 1#usize; rw [hi4] at this; simpa using this.2.1
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          set off := core.num.I64.wrapping_sub off0 o with hoff
          -- the in-object test, for `first`
          have inobj : (core.num.I64.saturating_add off (UScalar.hcast .I64 w) > 0#i64 ∧ off < size) →
              first.val ≤ i.val := fun ⟨c1, c2⟩ =>
            fmin i.val hlt' (by rw [hwi]; exact ⟨arX, off0, p0, hbo, c1, c2⟩)
          have hw8v : (UScalar.hcast IScalarTy.I64 w).val = 8 := by
            rw [u8_i64_val, hw8]; rfl
          -- the outside case: apart from every word
          have outside : (off.val ≤ -8 ∨ 8 * n.val ≤ off.val) →
              L1Inv ρ ar ws.val sLo sHi h o want.val first.val n.val (arX, seen, okX, i4) := by
            intro hout
            refine ⟨p0, s0, hlen, by dsimp only; omega, fun _ T hv hT ho hctx => ?_⟩
            show Seen ρ ws.val h o want.val first.val seen.val i4.val
            rw [hi4v]
            refine (inv hok T hv hT ho hctx).step_apart hlt' (fun k hk _ _ => ?_)
            rw [hwi]; dsimp only
            rw [haddr T hv hT]
            exact out_apart _ o off n.val k (by omega) hsmall hout
          split at hso
          · rename_i hpos
            split at hso
            · rename_i hlts
              split at hso
              · simp only [Result.ok.injEq, Prod.mk.injEq] at hso
                obtain ⟨rfl, rfl⟩ := hso
                exact ⟨p0, s0, hlen, by dsimp only; omega, fun h' => by simp at h'⟩
              · rename_i hw
                obtain ⟨i4', hmod, hso⟩ := (bind_eq_ok _ _ _).mp hso
                split at hso
                · simp only [Result.ok.injEq, Prod.mk.injEq] at hso
                  obtain ⟨rfl, rfl⟩ := hso
                  exact ⟨p0, s0, hlen, by dsimp only; omega, fun h' => by simp at h'⟩
                · rename_i hm0
                  split at hso
                  · simp only [Result.ok.injEq, Prod.mk.injEq] at hso
                    obtain ⟨rfl, rfl⟩ := hso
                    exact ⟨p0, s0, hlen, by dsimp only; omega, fun h' => by simp at h'⟩
                  · rename_i hneg
                    have hnn : 0 ≤ off.val := by
                      have : ¬ off.val < (0#i64).val := hneg
                      have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
                      rw [l0] at this; omega
                    obtain ⟨i5, hdiv, hso⟩ := (bind_eq_ok _ _ _).mp hso
                    set k := IScalar.hcast UScalarTy.Usize i5 with hk
                    obtain ⟨b1, hb1, hso⟩ := (bind_eq_ok _ _ _).mp hso
                    obtain ⟨i6, hi6, hso⟩ := (bind_eq_ok _ _ _).mp hso
                    obtain ⟨ok3, hok3, hso⟩ := (bind_eq_ok _ _ _).mp hso
                    obtain ⟨⟨_, back⟩, hmut, hso⟩ := (bind_eq_ok _ _ _).mp hso
                    have e5 : (back true, ok3) = (seenN, okN) := Result.ok_injective hso
                    simp only [Prod.mk.injEq] at e5
                    obtain ⟨rfl, rfl⟩ := e5
                    obtain ⟨hkl, hset⟩ := BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hmut
                    have hsz' : off.val < 8 * n.val := by
                      have : off.val < size.val := hlts; omega
                    have hmodv : off.val % 8 = 0 := by
                      have e1 := i64_mod8 hmod hnn
                      have : i4'.val = 0 := by
                        have : ¬ (i4' != 0#i64) = true := hm0
                        simp at this; rw [this]; try rfl
                      omega
                    have hi5 := i64_div8 hdiv hnn
                    have hkv : k.val = (off.val / 8).toNat := by
                      rw [hk, i64_usize i5 n (by omega) (by omega), hi5]
                    have hoffk : off.val = 8 * k.val := by omega
                    have hkn : k.val < n.val := by omega
                    have hseenlen : (back true).val.length = n.val := by
                      rw [hset true, List.length_set, hlen]
                    refine ⟨p0, s0, hseenlen, by dsimp only; omega, fun h3 T hv hT ho hctx => ?_⟩
                    show Seen ρ ws.val h o want.val first.val (back true).val i4.val
                    rw [hi4v, hset true]
                    unfold certcheck_mach.path_check.unseen_word at hok3
                    split at hok3
                    · simp only [Result.ok.injEq] at hok3; subst hok3; simp at h3
                    · rename_i hnseen
                      simp only [Result.ok.injEq] at hok3; subst hok3
                      have hvi : val = i6 := by simpa using h3
                      obtain ⟨-, hb1s⟩ := vec_index_some hb1
                      have hi6s : want.val[k.val]? = some i6 := slice_some hi6
                      have hS := inv hok T hv hT ho hctx
                      intro k' hk' hsk'
                      rcases seen_set (by rw [hlen]; exact hkn) hsk' with rfl | hold
                      · -- the word just written
                        refine ⟨i.val, hlt', by omega, inobj ⟨hpos, hlts⟩, ?_, ?_, fun j' _ h1 h2 => by omega⟩
                        · rw [hwi]; dsimp only; rw [haddr T hv hT]
                          exact word_addr_eq _ o off k.val (by omega) hoffk
                        · rw [hwi]; dsimp only; rw [hvi]
                          rw [List.getElem?_eq_some_iff] at hi6s; rw [hi6s.2]
                      · -- an earlier word, apart from this one
                        have hne : k' ≠ k.val := by
                          intro e; subst e; rw [hb1s] at hold
                          simp at hold; exact hnseen hold
                        have hS' := hS.step_apart hlt' (fun k2 hk2 hsk2 _ => by
                          rw [hwi]; dsimp only; rw [haddr T hv hT]
                          by_cases e2 : k2 = k.val
                          · exfalso; subst e2; rw [hb1s] at hsk2; simp at hsk2; exact hnseen hsk2
                          · exact word_word_apart _ o off n.val k2 k.val (by omega) hkn e2 hsmall hoffk)
                        exact hS' k' hk' hold
            · -- past the end
              rename_i hlts
              simp only [Result.ok.injEq, Prod.mk.injEq] at hso
              obtain ⟨rfl, rfl⟩ := hso
              exact outside (Or.inr (by
                have : ¬ off.val < size.val := hlts; omega))
          · -- before the start
            rename_i hpos
            simp only [Result.ok.injEq, Prod.mk.injEq] at hso
            obtain ⟨rfl, rfl⟩ := hso
            exact outside (Or.inl (by
              have : ¬ (0#i64).val < (core.num.I64.saturating_add off (UScalar.hcast .I64 w)).val := hpos
              rw [sat_add_val, hw8v] at this
              have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
              rw [l0] at this
              omega))
        · -- another base
          rename_i hb
          split at step
          · rename_i hif
            obtain ⟨⟨arZ, ok2⟩, hsub, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
            have hi2v : i2.val = i.val + 1 := by
              have := UScalar.add_equiv i 1#usize; rw [hi2] at this; simpa using this.2.1
            have e := Result.ok_injective step
            simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            rw [hok] at hsub
            obtain ⟨pz, sz, ap⟩ := loop1_loop0_apart (ρ := ρ) hsub
            cases ok2 with
            | false =>
              exact ⟨p0.trans pz, fun e => sz (s0 e), hlen, by dsimp only; omega, fun h' => by simp at h'⟩
            | true =>
              replace ap := ap rfl
              refine ⟨p0.trans pz, fun e => sz (s0 e), hlen, by dsimp only; omega, fun _ T hv hT ho hctx => ?_⟩
              show Seen ρ ws.val h o want.val first.val seen.val i2.val
              rw [hi2v]
              have hoX : arX.overflow = false := by
                cases hx : arX.overflow
                · rfl
                · exact absurd (sz hx) (by rw [ho]; simp)
              refine (inv hok T hv (pz.trans hT) hoX hctx).step_apart hlt' (fun k hk _ _ => ?_)
              have hd := ap T hv hT ho (fun hca k' _ hk' => hctx a w hca k' hk') k (Nat.zero_le _) (by omega)
              rw [hwi]; dsimp only
              rw [hw8] at hd
              exact ⟨hd.1, hd.2⟩
          · rename_i hif
            obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
            have hi2v : i2.val = i.val + 1 := by
              have := UScalar.add_equiv i 1#usize; rw [hi2] at this; simpa using this.2.1
            have e := Result.ok_injective step
            simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            refine ⟨p0, s0, hlen, by dsimp only; omega, fun _ T hv hT ho hctx => ?_⟩
            show Seen ρ ws.val h o want.val first.val seen.val i2.val
            rw [hi2v]
            refine (inv hok T hv hT ho hctx).step_apart hlt' (fun k hk _ ⟨j, hji, hfj⟩ => ?_)
            exfalso
            have : ¬ i > first := hif
            have : i.val ≤ first.val := by simpa using this
            omega
      · simp only [Result.ok.injEq] at step; cases step
    · simp only [Result.ok.injEq] at step; cases step
  · rintro ⟨arX, seen, okX, i⟩ y ⟨p0, s0, hlen, hi, inv⟩ step
    dsimp only at p0 s0 hlen hi inv
    unfold certcheck_mach.path_check.alloc_at_loop1.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨b, off0⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        replace step : (if b = h then _ else _) = ok (done y) := step
        split at step
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
        · split at step
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            simp at step
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            simp at step
      · rename_i hok
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e; subst e
        exact ⟨p0, s0, fun h' => absurd h' hok⟩
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e; subst e
      refine ⟨p0, s0, fun h' T hv hT ho hctx => ?_⟩
      have hle : ws.val.length ≤ i.val := by
        have := hge; simp only [alloc.vec.Vec.len, not_lt] at this; scalar_tac
      have : i.val = ws.val.length := by omega
      rw [← this]; exact inv h' T hv hT ho hctx
  · refine ⟨List.prefix_refl _, id, hs0, Nat.zero_le _, fun _ _ _ _ _ _ k _ hk => absurd hk (hs0f k)⟩

/-! ## `alloc_at` -/

/-- **`alloc_at` is sound**: an accepted object's word `k` reads `want[k]` in the path memory. -/
theorem alloc_at_reads {ρ : Nat → BitVec 64} {ar ar2 : Arena} {ps : certcheck_mach.path_check.P}
    {h : Std.U32} {o : Std.I64} {want : Slice Std.U32}
    (run : certcheck_mach.path_check.alloc_at ar ps h o want = ok (true, ar2))
    (mem8 : ∀ x : Write, x ∈ ps.mem.val → x.2.1 = 8#u8) (hwl : want.val.length < 2 ^ 59) :
    ar.nodes.val <+: ar2.nodes.val ∧ (ar.overflow = true → ar2.overflow = true) ∧
      ∀ T, SumVal ρ T → ar2.nodes.val <+: T.nodes.val → ar2.overflow = false →
        (∀ a w, (certcheck_mach.path_check.alloc_apart_ctx T a w = ok true ∨
            certcheck_mach.path_check.alloc_apart_stack T a w ps.stack_lo ps.stack_hi = ok true) →
          ∀ k, k < want.val.length →
            BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wordAddr ρ h o k) 8) →
        ∀ (M : BeamcProofs.Sim.Memory) k (hk : k < want.val.length),
          (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M ps.mem.val).read64 (wordAddr ρ h o k) =
            ρ want.val[k].val := by
  unfold certcheck_mach.path_check.alloc_at at run
  simp only [lift, bind_ok] at run
  obtain ⟨size, hsize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨first1, hf, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨seen, hseen, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨ar1, seen1, ok1⟩, hl1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ok2, hl2, run⟩ := (bind_eq_ok _ _ _).mp run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hnv : (UScalar.hcast .I64 (Slice.len want)).val = (want.val.length : Int) := by
    rw [UScalar.hcast_val_eq]
    have hb := (Slice.len want).hBounds
    have : (Slice.len want).val = want.val.length := by simp [Slice.len]
    apply Int.bmod_eq_of_le <;> simp at * <;> omega
  have hsv : size.val = 8 * want.val.length := by
    have e := IScalar.mul_equiv (8#i64) (UScalar.hcast .I64 (Slice.len want))
    have hm : 8#i64 * UScalar.hcast .I64 (Slice.len want) =
        IScalar.mul (8#i64) (UScalar.hcast .I64 (Slice.len want)) := rfl
    rw [← hm, hsize] at e
    try simp only at e
    rw [e.2.2.1, hnv]; simp
  have hsmall : 8 * want.val.length + 8 ≤ 2 ^ 63 := by omega
  obtain ⟨-, fmin⟩ := loop0_first hf
  have hseenv : seen.val = List.replicate (Slice.len want).val false := by
    have sp := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) (Slice.len want) false rfl
    rw [hseen, Aeneas.Std.WP.spec_ok] at sp
    rw [sp]; simp [alloc.vec.Vec.new, List.resize]
  have hnlen : (Slice.len want).val = want.val.length := by simp [Slice.len]
  obtain ⟨hok1, hall⟩ := loop2_all hl2
  subst hok1
  obtain ⟨p1, s1, hS⟩ := loop1_seen (ρ := ρ) hl1 hnlen (by rw [hsv, hnlen]) (by rw [hnlen]; exact hsmall)
    (by rw [hseenv, List.length_replicate]) (by intro k; rw [hseenv]; simp [List.getElem?_replicate])
    fmin mem8
  refine ⟨p1, s1, fun T hv hT ho hctx M k hk => ?_⟩
  obtain ⟨j, hj, -, -, ha, hval, later⟩ := hS T hv hT ho (by rw [hnlen]; exact hctx) k hk (hall k (by rw [hnlen]; exact hk))
  exact BeamcProofs.RouteB.Checker.AllocMem.applyWrites_last ρ M ps.mem.val _ _ j hj ha hval
    (fun j' hj' hjj' => later j' hj' hjj' hj')

end BeamcProofs.RouteB.Checker.AllocAt
