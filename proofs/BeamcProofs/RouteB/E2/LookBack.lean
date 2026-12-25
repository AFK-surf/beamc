import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.Sim.MachToIsa

/-!
# E2 producer, the look-backs (LOOKBACK-WRITERS, Lean half)

`segprod::const_before` / `xentry_before` look back from a call at `pos` for the op that set
register `r` (`MovRI r k` / `LeaSym r, XEntry(f)`), stopping at every op that `may_write` `r`
(#1951: fail-closed, the single source of the stop rule). The machine fact the users of a found
value need ("`r` holds `k` at the call") is the two halves here:

* `const_before_sound` / `xentry_before_sound` / `prim_desc_before_sound`: a `Some` names op
  `j < pos` that sets `r`, and no op strictly between `j` and `pos` has `may_write … r`;
* `machStep_keeps`: a local `MachStep` at an op without `may_write … r` leaves `r` (and moves to
  the next op unless it is a taken `Jcc`).

The four users (T8 packed MFA, T8 `call_bif_direct`, T13 `exact`, T14 `rt_row_call`) read argument
registers. The registers a lowering uses as scratch beyond `MachOp`'s operands are not in this
`MachStep` model; that they are disjoint from the argument registers is the ISA layer's (B 12-19).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- Partial-correctness induction for a loop that terminates by a measure, from `= ok`. -/
private theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (ControlFlow.done y) → Q y) ∧
      (∀ x', body x = ok (ControlFlow.cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

/-- No op between `j` and `pos` (exclusive) may write `r`. -/
def NoWriter (mf : BeamcCore.Mach.mach.PhysMachFunction) (r : Std.U8) (lo hi : Nat) : Prop :=
  ∀ q, lo ≤ q → q < hi → ∃ op, mf.ops.val[q]? = some op ∧ mach_verify.segprod.may_write op r = ok false

/-! ## `const_before` -/

/-- One iteration of `const_before`'s loop that continues: it read op `i - 1`; a `MovRI r imm`
records `imm` and stops, any other op continues with `done` = its `may_write … r`. -/
theorem const_before_body_cont {mf : BeamcCore.Mach.mach.PhysMachFunction} {r : Std.U8}
    {out : Option Std.U64} {dn : Bool} {i : Std.Usize} {x' : Option Std.U64 × Bool × Std.Usize}
    (h : mach_verify.segprod.const_before_loop.body mf r out dn i = ok (ControlFlow.cont x')) :
    dn = false ∧ 0 < i.val ∧ ∃ i1 op, i1.val = i.val - 1 ∧ mf.ops.val[i1.val]? = some op ∧
      ((∃ imm, op = .MovRI r imm ∧ x' = (some imm, true, i1)) ∨
       ((∀ imm, op ≠ .MovRI r imm) ∧ ∃ b, mach_verify.segprod.may_write op r = ok b ∧
          x' = (out, b, i1))) := by
  unfold mach_verify.segprod.const_before_loop.body at h
  split at h
  swap
  · simp at h
  rename_i hpos
  split at h
  · simp at h
  rename_i hdn
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  have hdn' : dn = false := by simpa using hdn
  have hpos' : 0 < i.val := by scalar_tac
  refine ⟨hdn', hpos', i1, mo, usub_val hi1, vidx_some hmo, ?_⟩
  subst hdn'
  cases mo with
  | MovRI dst imm =>
    simp only at h
    split at h
    · rename_i he
      have hx : x' = (some imm, true, i1) := by simpa using h.symm
      left
      exact ⟨imm, by rw [he], hx⟩
    · rename_i hne
      right
      refine ⟨fun imm' e => (by injection e with e1 e2; exact hne e1), false, ?_, by simpa using h.symm⟩
      simp [mach_verify.segprod.may_write, hne]
  | _ =>
    simp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    right
    refine ⟨fun imm e => (by injection e), b, hb, ?_⟩
    cases b <;> simpa using h.symm

/-- **`const_before` is sound**: a `Some k` names an op `j < pos` that is `MovRI r k`, and no op
strictly between `j` and `pos` may write `r`. -/
theorem const_before_sound {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize}
    {r : Std.U8} {k : Std.U64}
    (h : mach_verify.segprod.const_before mf pos r = ok (some k)) :
    ∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.MovRI r k) ∧ NoWriter mf r (j + 1) pos.val := by
  unfold mach_verify.segprod.const_before mach_verify.segprod.const_before_loop at h
  let I : Option Std.U64 × Bool × Std.Usize → Prop := fun x =>
    x.2.2.val ≤ pos.val ∧
    (x.2.1 = false → x.1 = none ∧ NoWriter mf r x.2.2.val pos.val) ∧
    (x.2.1 = true → ∀ k, x.1 = some k →
      x.2.2.val < pos.val ∧ mf.ops.val[x.2.2.val]? = some (.MovRI r k) ∧
        NoWriter mf r (x.2.2.val + 1) pos.val)
  let Q : Option Std.U64 → Prop := fun y => ∀ k, y = some k →
    ∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.MovRI r k) ∧ NoWriter mf r (j + 1) pos.val
  refine loop_ind _ (fun x => x.2.2.val) I Q ?_ (none, false, pos) (some k) ?_ h k rfl
  · rintro ⟨out, dn, i⟩ ⟨hle, hfalse, htrue⟩
    simp only at hle hfalse htrue
    constructor
    · intro y hy k' hk'
      simp only [] at hy
      unfold mach_verify.segprod.const_before_loop.body at hy
      split at hy
      · split at hy
        · rename_i _ hdn
          have e := Result.ok_injective hy
          simp only [ControlFlow.done.injEq] at e
          subst e
          obtain ⟨h1, h2, h3⟩ := htrue (by simpa using hdn) k' hk'
          exact ⟨i.val, h1, h2, h3⟩
        · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨mo, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases mo <;> simp only at hy <;>
            first
            | (split at hy <;> simp at hy)
            | (obtain ⟨b, _, hy⟩ := (bind_eq_ok _ _ _).mp hy; cases b <;> simp at hy)
      · have e := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at e
        subst e
        cases dn
        · obtain ⟨hn, -⟩ := hfalse rfl
          simp [hn] at hk'
        · obtain ⟨h1, h2, h3⟩ := htrue rfl k' hk'
          exact ⟨i.val, h1, h2, h3⟩
    · intro x' hx'
      simp only [] at hx'
      obtain ⟨rfl, hpos, i1, op, hi1, hop, hcase⟩ := const_before_body_cont hx'
      obtain ⟨hn, hnw⟩ := hfalse rfl
      have hi1lt : i1.val < i.val := by omega
      rcases hcase with ⟨imm, rfl, rfl⟩ | ⟨_, b, hb, rfl⟩
      · refine ⟨⟨by simp only; omega, fun h => by simp at h, fun _ k1 hk1 => ?_⟩, by simp only; omega⟩
        simp only [Option.some.injEq] at hk1
        subst hk1
        refine ⟨by simp only; omega, hop, ?_⟩
        intro q hq1 hq2
        exact hnw q (by simp only at hq1; omega) hq2
      · refine ⟨⟨by simp only; omega, fun hb0 => ⟨hn, ?_⟩, fun hb1 k1 hk1 => by simp [hn] at hk1⟩,
          by simp only; omega⟩
        intro q hq1 hq2
        simp only at hq1 hb0
        subst hb0
        rcases Nat.lt_or_ge q i.val with hq | hq
        · have : q = i1.val := by omega
          subst this
          exact ⟨op, hop, hb⟩
        · exact hnw q hq hq2
  · exact ⟨by simp, fun _ => ⟨rfl, fun q h1 h2 => by simp at h1; omega⟩, fun h => by simp at h⟩

/-! ## `count_before` -/

theorem copy_src_some {op : beamc_core.mach.MachOp} {r s : Std.U8}
    (h : mach_verify.segprod.copy_src op r = ok (some s)) : op = .MovRR r s := by
  cases op <;> simp [mach_verify.segprod.copy_src] at h ⊢
  split at h <;> simp_all

/-- What `count_before` found is `const_before`'s constant, or the op right before `pos` copies a
register to `r` whose constant before the copy it is. -/
theorem count_before_some {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize}
    {r : Std.U8} {k : Std.U64}
    (h : mach_verify.segprod.count_before mf pos r = ok (some k)) :
    mach_verify.segprod.const_before mf pos r = ok (some k) ∨
      ∃ (q : Std.Usize) (s : Std.U8), q.val + 1 = pos.val ∧
        mf.ops.val[q.val]? = some (.MovRR r s) ∧
        mach_verify.segprod.const_before mf q s = ok (some k) := by
  unfold mach_verify.segprod.count_before at h
  split at h
  · simp at h
  rename_i hpos
  have hpos' : 0 < pos.val := by scalar_tac
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact Or.inl h
  | some s =>
    try dsimp only at h
    have v := usub_val hi
    refine Or.inr ⟨i, s, by omega, by rw [← copy_src_some ho]; exact vidx_some hmo, ?_⟩
    first
      | exact h
      | (obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
         have v1 := usub_val hi1
         rwa [UScalar.eq_of_val_eq (show i1.val = i.val by omega)] at h)

/-! ## `xentry_before` -/

/-- One iteration of `xentry_before`'s loop that continues: it read op `i - 1`; a `LeaSym r, XEntry f`
records `f` and stops, any other op continues with `done` = its `may_write … r`. -/
theorem xentry_before_body_cont {mf : BeamcCore.Mach.mach.PhysMachFunction} {r : Std.U8}
    {out : Option Std.U32} {dn : Bool} {i : Std.Usize} {x' : Option Std.U32 × Bool × Std.Usize}
    (h : mach_verify.segprod.xentry_before_loop.body mf r out dn i = ok (ControlFlow.cont x')) :
    dn = false ∧ 0 < i.val ∧ ∃ i1 op, i1.val = i.val - 1 ∧ mf.ops.val[i1.val]? = some op ∧
      ((∃ f, op = .LeaSym r (.XEntry f) ∧ x' = (some f, true, i1)) ∨
       ((∀ f, op ≠ .LeaSym r (.XEntry f)) ∧ ∃ b, mach_verify.segprod.may_write op r = ok b ∧
          x' = (out, b, i1))) := by
  unfold mach_verify.segprod.xentry_before_loop.body at h
  split at h
  swap
  · simp at h
  rename_i hpos
  split at h
  · simp at h
  rename_i hdn
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  have hdn' : dn = false := by simpa using hdn
  have hpos' : 0 < i.val := by scalar_tac
  refine ⟨hdn', hpos', i1, mo, usub_val hi1, vidx_some hmo, ?_⟩
  subst hdn'
  cases mo with
  | LeaSym dst sym =>
    simp only at h
    split at h
    · rename_i he
      cases sym with
      | XEntry f =>
        have hx : x' = (some f, true, i1) := by simpa using h.symm
        left
        exact ⟨f, by rw [he], hx⟩
      | _ =>
        have hx : x' = (out, true, i1) := by simpa using h.symm
        right
        refine ⟨fun f e => (by injection e with e1 e2; injection e2), true, ?_, hx⟩
        simp [mach_verify.segprod.may_write, he]
    · rename_i hne
      right
      refine ⟨fun f e => (by injection e with e1 e2; exact hne e1), false, ?_, by simpa using h.symm⟩
      simp [mach_verify.segprod.may_write, hne]
  | _ =>
    simp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    right
    refine ⟨fun f e => (by injection e), b, hb, ?_⟩
    cases b <;> simpa using h.symm

/-- **`xentry_before` is sound**: a `Some k` names an op `j < pos` that is `LeaSym r, XEntry k`, and no op
strictly between `j` and `pos` may write `r`. -/
theorem xentry_before_sound {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize}
    {r : Std.U8} {k : Std.U32}
    (h : mach_verify.segprod.xentry_before mf pos r = ok (some k)) :
    ∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.LeaSym r (.XEntry k)) ∧ NoWriter mf r (j + 1) pos.val := by
  unfold mach_verify.segprod.xentry_before mach_verify.segprod.xentry_before_loop at h
  let I : Option Std.U32 × Bool × Std.Usize → Prop := fun x =>
    x.2.2.val ≤ pos.val ∧
    (x.2.1 = false → x.1 = none ∧ NoWriter mf r x.2.2.val pos.val) ∧
    (x.2.1 = true → ∀ k, x.1 = some k →
      x.2.2.val < pos.val ∧ mf.ops.val[x.2.2.val]? = some (.LeaSym r (.XEntry k)) ∧
        NoWriter mf r (x.2.2.val + 1) pos.val)
  let Q : Option Std.U32 → Prop := fun y => ∀ k, y = some k →
    ∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.LeaSym r (.XEntry k)) ∧ NoWriter mf r (j + 1) pos.val
  refine loop_ind _ (fun x => x.2.2.val) I Q ?_ (none, false, pos) (some k) ?_ h k rfl
  · rintro ⟨out, dn, i⟩ ⟨hle, hfalse, htrue⟩
    simp only at hle hfalse htrue
    constructor
    · intro y hy k' hk'
      simp only [] at hy
      unfold mach_verify.segprod.xentry_before_loop.body at hy
      split at hy
      · split at hy
        · rename_i _ hdn
          have e := Result.ok_injective hy
          simp only [ControlFlow.done.injEq] at e
          subst e
          obtain ⟨h1, h2, h3⟩ := htrue (by simpa using hdn) k' hk'
          exact ⟨i.val, h1, h2, h3⟩
        · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨mo, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases mo <;> simp only at hy <;>
            first
            | (split at hy <;> (try split at hy) <;> simp at hy)
            | (obtain ⟨b, _, hy⟩ := (bind_eq_ok _ _ _).mp hy; cases b <;> simp at hy)
      · have e := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at e
        subst e
        cases dn
        · obtain ⟨hn, -⟩ := hfalse rfl
          simp [hn] at hk'
        · obtain ⟨h1, h2, h3⟩ := htrue rfl k' hk'
          exact ⟨i.val, h1, h2, h3⟩
    · intro x' hx'
      simp only [] at hx'
      obtain ⟨rfl, hpos, i1, op, hi1, hop, hcase⟩ := xentry_before_body_cont hx'
      obtain ⟨hn, hnw⟩ := hfalse rfl
      have hi1lt : i1.val < i.val := by omega
      rcases hcase with ⟨fx, rfl, rfl⟩ | ⟨_, b, hb, rfl⟩
      · refine ⟨⟨by simp only; omega, fun h => by simp at h, fun _ k1 hk1 => ?_⟩, by simp only; omega⟩
        simp only [Option.some.injEq] at hk1
        subst hk1
        refine ⟨by simp only; omega, hop, ?_⟩
        intro q hq1 hq2
        exact hnw q (by simp only at hq1; omega) hq2
      · refine ⟨⟨by simp only; omega, fun hb0 => ⟨hn, ?_⟩, fun hb1 k1 hk1 => by simp [hn] at hk1⟩,
          by simp only; omega⟩
        intro q hq1 hq2
        simp only at hq1 hb0
        subst hb0
        rcases Nat.lt_or_ge q i.val with hq | hq
        · have : q = i1.val := by omega
          subst this
          exact ⟨op, hop, hb⟩
        · exact hnw q hq hq2
  · exact ⟨by simp, fun _ => ⟨rfl, fun q h1 h2 => by simp at h1; omega⟩, fun h => by simp at h⟩

/-! ## `prim_desc_before` -/

theorem cast_u32_usize_val (l : Std.U32) : (UScalar.cast .Usize l).val = l.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hp : l.val < 4294967296 := by scalar_tac
  have hb : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    have h32 : (4294967296 : Nat) = 2 ^ 32 := by rfl
    rw [h32]
    apply Nat.pow_le_pow_right (by decide)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  omega

/-- One iteration of `prim_desc_before`'s loop that continues: it read op `i - 1`; a
`PrimDesc r l` with `l` inside `prims` records that primitive's `prim_key` and stops, any other op
continues with `done` = its `may_write … r` (a `PrimDesc r l` with `l` past `prims` stops with
`out` unchanged, and `may_write` of it is `true`). -/
theorem prim_desc_before_body_cont {mf : BeamcCore.Mach.mach.PhysMachFunction} {r : Std.U8}
    {out : Option (Std.U32 × alloc.vec.Vec Std.U64)} {dn : Bool} {i : Std.Usize}
    {x' : Option (Std.U32 × alloc.vec.Vec Std.U64) × Bool × Std.Usize}
    (h : mach_verify.segprod.prim_desc_before_loop.body mf r out dn i = ok (ControlFlow.cont x')) :
    dn = false ∧ 0 < i.val ∧ ∃ i1 op, i1.val = i.val - 1 ∧ mf.ops.val[i1.val]? = some op ∧
      ((∃ l pd pk, op = .PrimDesc r l ∧ mf.prims.val[l.val]? = some pd ∧
          encode.prim_key pd = ok pk ∧ x' = (some pk, true, i1)) ∨
       (∃ b, mach_verify.segprod.may_write op r = ok b ∧ x' = (out, b, i1))) := by
  unfold mach_verify.segprod.prim_desc_before_loop.body at h
  split at h
  swap
  · simp at h
  rename_i hpos
  split at h
  · simp at h
  rename_i hdn
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  have hdn' : dn = false := by simpa using hdn
  have hpos' : 0 < i.val := by scalar_tac
  refine ⟨hdn', hpos', i1, mo, usub_val hi1, vidx_some hmo, ?_⟩
  subst hdn'
  cases mo with
  | PrimDesc dst l =>
    simp only at h
    split at h
    · rename_i he
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      split at h
      · obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨po, hpo, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨pk, hpk, h⟩ := (bind_eq_ok _ _ _).mp h
        have hi4' : i4.val = l.val := by
          rw [← (Result.ok_injective hi4)]; exact cast_u32_usize_val l
        left
        refine ⟨l, po, pk, by rw [he], ?_, hpk, by simpa using h.symm⟩
        rw [← hi4']; exact vidx_some hpo
      · right
        refine ⟨true, ?_, by simpa using h.symm⟩
        simp [mach_verify.segprod.may_write, he]
    · rename_i hne
      right
      refine ⟨false, ?_, by simpa using h.symm⟩
      simp [mach_verify.segprod.may_write, hne]
  | _ =>
    simp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    right
    refine ⟨b, hb, ?_⟩
    cases b <;> simpa using h.symm

/-- **`prim_desc_before` is sound**: a `Some pk` names an op `j < pos` that is `PrimDesc r l` with
`l` inside `prims` and `pk` the `prim_key` of `prims[l]`, and no op strictly between `j` and `pos`
may write `r`. -/
theorem prim_desc_before_sound {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize}
    {r : Std.U8} {pk : Std.U32 × alloc.vec.Vec Std.U64}
    (h : mach_verify.segprod.prim_desc_before mf pos r = ok (some pk)) :
    ∃ j l pd, j < pos.val ∧ mf.ops.val[j]? = some (.PrimDesc r l) ∧
      mf.prims.val[l.val]? = some pd ∧ encode.prim_key pd = ok pk ∧
      NoWriter mf r (j + 1) pos.val := by
  unfold mach_verify.segprod.prim_desc_before mach_verify.segprod.prim_desc_before_loop at h
  let I : Option (Std.U32 × alloc.vec.Vec Std.U64) × Bool × Std.Usize → Prop := fun x =>
    x.2.2.val ≤ pos.val ∧
    (x.2.1 = false → x.1 = none ∧ NoWriter mf r x.2.2.val pos.val) ∧
    (x.2.1 = true → ∀ k, x.1 = some k →
      ∃ l pd, x.2.2.val < pos.val ∧ mf.ops.val[x.2.2.val]? = some (.PrimDesc r l) ∧
        mf.prims.val[l.val]? = some pd ∧ encode.prim_key pd = ok k ∧
        NoWriter mf r (x.2.2.val + 1) pos.val)
  let Q : Option (Std.U32 × alloc.vec.Vec Std.U64) → Prop := fun y => ∀ k, y = some k →
    ∃ j l pd, j < pos.val ∧ mf.ops.val[j]? = some (.PrimDesc r l) ∧
      mf.prims.val[l.val]? = some pd ∧ encode.prim_key pd = ok k ∧ NoWriter mf r (j + 1) pos.val
  refine loop_ind _ (fun x => x.2.2.val) I Q ?_ (none, false, pos) (some pk) ?_ h pk rfl
  · rintro ⟨out, dn, i⟩ ⟨hle, hfalse, htrue⟩
    simp only at hle hfalse htrue
    constructor
    · intro y hy k' hk'
      simp only [] at hy
      unfold mach_verify.segprod.prim_desc_before_loop.body at hy
      split at hy
      · split at hy
        · rename_i _ hdn
          have e := Result.ok_injective hy
          simp only [ControlFlow.done.injEq] at e
          subst e
          obtain ⟨l, pd, h1, h2, h3, h4, h5⟩ := htrue (by simpa using hdn) k' hk'
          exact ⟨i.val, l, pd, h1, h2, h3, h4, h5⟩
        · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨mo, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases mo <;> simp only at hy <;>
            first
            | (split at hy
               · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
                 try dsimp only at hy
                 split at hy
                 · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
                   obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
                   obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
                   simp at hy
                 · simp at hy
               · simp at hy)
            | (obtain ⟨b, _, hy⟩ := (bind_eq_ok _ _ _).mp hy; cases b <;> simp at hy)
      · have e := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at e
        subst e
        cases dn
        · obtain ⟨hn, -⟩ := hfalse rfl
          simp [hn] at hk'
        · obtain ⟨l, pd, h1, h2, h3, h4, h5⟩ := htrue rfl k' hk'
          exact ⟨i.val, l, pd, h1, h2, h3, h4, h5⟩
    · intro x' hx'
      simp only [] at hx'
      obtain ⟨rfl, hpos, i1, op, hi1, hop, hcase⟩ := prim_desc_before_body_cont hx'
      obtain ⟨hn, hnw⟩ := hfalse rfl
      have hi1lt : i1.val < i.val := by omega
      rcases hcase with ⟨l, pd, pk1, rfl, hpd, hpk1, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨⟨by simp only; omega, fun h => by simp at h, fun _ k1 hk1 => ?_⟩, by simp only; omega⟩
        simp only [Option.some.injEq] at hk1
        subst hk1
        refine ⟨l, pd, by simp only; omega, hop, hpd, hpk1, ?_⟩
        intro q hq1 hq2
        exact hnw q (by simp only at hq1; omega) hq2
      · refine ⟨⟨by simp only; omega, fun hb0 => ⟨hn, ?_⟩, fun hb1 k1 hk1 => by simp [hn] at hk1⟩,
          by simp only; omega⟩
        intro q hq1 hq2
        simp only at hq1 hb0
        subst hb0
        rcases Nat.lt_or_ge q i.val with hq | hq
        · have : q = i1.val := by omega
          subst this
          exact ⟨op, hop, hb⟩
        · exact hnw q hq hq2
  · exact ⟨by simp, fun _ => ⟨rfl, fun q h1 h2 => by simp at h1; omega⟩, fun h => by simp at h⟩

/-! ## The step lemma -/

theorem ne_of_mw {d r : Std.U8} (hw : (ok (decide (d = r)) : Result Bool) = ok false) : r.val ≠ d.val := by
  intro e
  have : d = r := (UScalar.eq_of_val_eq e).symm
  simp [this] at hw

theorem alu_regs (m : BeamcProofs.Sim.MState) (op : beamc_core.mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).regs = Function.update m.regs d (BeamcProofs.Sim.aluVal op a b) := by
  cases op <;> simp only [BeamcProofs.Sim.MState.alu] <;> (try split) <;> rfl

theorem shift_regs (m : BeamcProofs.Sim.MState) (op : beamc_core.mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).regs =
      Function.update m.regs d (BeamcProofs.Sim.shiftVal op (m.regs n) (amt.val % 64)) := by
  simp only [BeamcProofs.Sim.MState.shift]; split <;> rfl

/-- **A local step at an op that does not `may_write r` leaves `r`.** The op's other effects
(memory, flags, the next pc or a taken `Jcc`'s label) are the step's own. -/
theorem machStep_keeps {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    {op : beamc_core.mach.MachOp} {r : Std.U8}
    (h : BeamcProofs.Sim.MachStep ops m m') (hop : ops[m.pc]? = some op)
    (hw : mach_verify.segprod.may_write op r = ok false) :
    m'.regs r.val = m.regs r.val := by
  cases h with
  | label hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact absurd hw (by simp)
  | movRR hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | movFF hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | movFG hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | movGF hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | movRI hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | load hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | store hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | loadF hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | storeF hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | lea hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | aluRR hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    show (BeamcProofs.Sim.MState.alu _ _ _ _ _).regs r.val = _
    rw [alu_regs]; exact Function.update_of_ne (ne_of_mw hw) _ _
  | aluRI hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    show (BeamcProofs.Sim.MState.alu _ _ _ _ _).regs r.val = _
    rw [alu_regs]; exact Function.update_of_ne (ne_of_mw hw) _ _
  | mulOvf hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | shift hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    show (BeamcProofs.Sim.MState.shift _ _ _ _ _).regs r.val = _
    rw [shift_regs]; exact Function.update_of_ne (ne_of_mw hw) _ _
  | bswap hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | rorRI hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | loadIdx hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | floatNeg hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact absurd hw (by simp)
  | divRem hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact absurd hw (by simp)
  | leaSym hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | primDesc hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | floatCmp hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | floatBin hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | floatSqrt hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | intToFloat hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | floatToInt hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | cmpRR hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | cmpRI hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | setCC hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    exact Function.update_of_ne (ne_of_mw hw) _ _
  | jmp hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | jccTaken hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl
  | jccNot hop' =>
    obtain rfl := Option.some.inj (hop.symm.trans hop')
    simp only [mach_verify.segprod.may_write] at hw
    rfl

end BeamcProofs.RouteB.E2
