import BeamcProofs.CertCheck.MemRead
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

/-!
# Calibration sample: the meaning of `mem_read` (rule 5, semantic half)

`mem_read` against the byte memory MachEv uses (V2, widening calibration 12-13), over a
**valuation** `ρ` of the path's nodes (one word per node: the address words the target run
computed). `DenoteW` is a relation (a value node denotes every word representing its value), so
"same node, same address" — what `mem_read`'s `a == addr` test uses — needs a functional
valuation; the `walk_sound` statement should carry one.

* `base_off_sound`: `base_off` is `ρ a = ρ base + k` when `ρ` respects `Add`/`Sub` of an `Imm`
  (`AddrVal`).
* `disjoint_sound`: a `true` from `disjoint` gives modular byte-range disjointness (since #1481
  `disjoint` answers `true` only for the same base, so no region premise is left).
* `mem_read_sem`: with the path's memory the entry memory plus the path's writes in order
  (8-byte stores, as MachEv's `Store`), a found write gives the word read; no write found gives
  the entry memory's read (the `Load` node).
-/

namespace BeamcProofs.CertCheck.MemReadSem

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim
open BeamcProofs.CertCheck.MemRead

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node

theorem get_ok {ar : Arena} {x : Std.U32} {n : Node}
    (h : ssa_sym.sym.Arena.get ar x = ok n) : ar.nodes.val[x.val]? = some n := by
  unfold ssa_sym.sym.Arena.get at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = x.val := by
    have e := Result.ok_injective hi
    rw [← e]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ h
  rw [← hiv]
  exact List.getElem?_eq_getElem hlt

variable (ρ : Std.U32 → BitVec 64)

/-- The valuation respects the address shapes `base_off` reads. -/
structure AddrVal (ar : Arena) : Prop where
  add : ∀ (i b k : Std.U32) (c : Std.U64), ar.nodes.val[i.val]? = some (.Add b k) →
    ar.nodes.val[k.val]? = some (.Imm c) → ρ i = ρ b + c.bv
  sub : ∀ (i b k : Std.U32) (c : Std.U64), ar.nodes.val[i.val]? = some (.Sub b k) →
    ar.nodes.val[k.val]? = some (.Imm c) → ρ i = ρ b - c.bv

variable {ρ}

/-- **`base_off` is sound**: `ρ a = ρ base + k`. -/
theorem base_off_sound {ar : Arena} (val : AddrVal ρ ar) {a b : Std.U32} {k : Std.I64}
    (h : certcheck_mach.base_off ar a = ok (b, k)) : ρ a = ρ b + k.bv := by
  unfold certcheck_mach.base_off at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := get_ok hn
  cases n
  all_goals first
    | (okc h; simp)
    | skip
  · -- Add
    rename_i b' k'
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hn1' := get_ok hn1
    cases n1
    all_goals first
      | (okc h; simp)
      | skip
    rename_i c
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    have e := Result.ok_injective hi
    subst e
    rw [val.add _ _ _ _ hn' hn1']
    have hc : (UScalar.hcast IScalarTy.I64 c).bv = c.bv := by
      rw [UScalar.hcast_bv_eq]; exact BitVec.setWidth_eq _
    exact congrArg (ρ b + ·) hc.symm
  · -- Sub
    rename_i b' k'
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hn1' := get_ok hn1
    cases n1
    all_goals first
      | (okc h; simp)
      | skip
    rename_i c
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    have e := Result.ok_injective hi
    subst e
    have e1 := Result.ok_injective hi1
    subst e1
    rw [val.sub _ _ _ _ hn' hn1']
    have hc : (UScalar.hcast IScalarTy.I64 c).bv = c.bv := by
      rw [UScalar.hcast_bv_eq]; exact BitVec.setWidth_eq _
    have h2 : (-c.bv : BitVec 64) = -((UScalar.hcast IScalarTy.I64 c).bv : BitVec 64) := by
      rw [hc]
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (ρ b + ·) h2

/-- Modular byte-range disjointness of `[A, A + wa)` and `[B, B + wb)`. -/
def ByteApart (A : BitVec 64) (wa : Nat) (B : BitVec 64) (wb : Nat) : Prop :=
  wa ≤ (B - A).toNat ∧ wb ≤ (A - B).toNat

/-- **`disjoint` is sound** (#1481: only the same-base branch answers `true`). -/
theorem disjoint_sound {ar : Arena} (val : AddrVal ρ ar)
    {a b : Std.U32} {wa wb : Std.U8} (h : certcheck_mach.disjoint ar a wa b wb = ok true) :
    ByteApart (ρ a) wa.val (ρ b) wb.val := by
  unfold certcheck_mach.disjoint at h
  obtain ⟨⟨ba, ka⟩, hba, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bb, kb⟩, hbb, h⟩ := (bind_eq_ok _ _ _).mp h
  have ea := base_off_sound val hba
  have eb := base_off_sound val hbb
  replace h : (if ba = bb then do
      let i ← lift (IScalar.hcast .U64 kb)
      let i1 ← lift (IScalar.hcast .U64 ka)
      let d_ab ← lift (core.num.U64.wrapping_sub i i1)
      let i2 ← lift (IScalar.hcast .U64 ka)
      let i3 ← lift (IScalar.hcast .U64 kb)
      let d_ba ← lift (core.num.U64.wrapping_sub i2 i3)
      let i4 ← lift (UScalar.cast .U64 wa)
      if d_ab >= i4 then do
        let i5 ← lift (UScalar.cast .U64 wb)
        ok (d_ba >= i5)
      else ok false
    else ok false) = ok true := h
  split at h
  · rename_i hsame
    subst hsame
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨d_ab, hdab, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨d_ba, hdba, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hi hi1 hdab hi2 hi3 hdba hi4
    have := Result.ok_injective hi; subst this
    have := Result.ok_injective hi1; subst this
    have := Result.ok_injective hdab; subst this
    have := Result.ok_injective hi2; subst this
    have := Result.ok_injective hi3; subst this
    have := Result.ok_injective hdba; subst this
    have := Result.ok_injective hi4; subst this
    split at h
    · rename_i hge
      obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi5
      have := Result.ok_injective hi5; subst this
      have e := Result.ok_injective h
      have hge2 : (UScalar.cast .U64 wb).val ≤
          (core.num.U64.wrapping_sub (IScalar.hcast .U64 ka) (IScalar.hcast .U64 kb)).val := by
        simpa using e
      have hge1 : (UScalar.cast .U64 wa).val ≤
          (core.num.U64.wrapping_sub (IScalar.hcast .U64 kb) (IScalar.hcast .U64 ka)).val := hge
      have cwa : (UScalar.cast .U64 wa).val = wa.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have cwb : (UScalar.cast .U64 wb).val = wb.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have dab : (core.num.U64.wrapping_sub (IScalar.hcast .U64 kb) (IScalar.hcast .U64 ka)).val =
          (ρ b - ρ a).toNat := by
        rw [ea, eb]
        simp [UScalar.val, IScalar.hcast_bv_eq]
      have dba : (core.num.U64.wrapping_sub (IScalar.hcast .U64 ka) (IScalar.hcast .U64 kb)).val =
          (ρ a - ρ b).toNat := by
        rw [ea, eb]
        simp [UScalar.val, IScalar.hcast_bv_eq]
      exact ⟨by rw [← dab, ← cwa]; exact hge1, by rw [← dba, ← cwb]; exact hge2⟩
    · okc h
  · okc h

/-! ## The path memory and the last write -/

variable (ρ) in
/-- The path's memory: the entry memory with the path's writes, in order (8-byte stores). -/
def applyWrites (M : Memory) (ws : List Write) : Memory :=
  ws.foldl (fun m x => m.write64 (ρ x.1) (ρ x.2.2)) M

/-- Writes apart from the read leave it. -/
theorem readSized_applyWrites_apart (M : Memory) (ws : List Write) (B : BitVec 64) {wb : Nat}
    (hwb : wb = 1 ∨ wb = 2 ∨ wb = 4 ∨ wb = 8)
    (apart : ∀ x ∈ ws, ByteApart (ρ x.1) 8 B wb) :
    (applyWrites ρ M ws).readSized B wb = M.readSized B wb := by
  induction ws generalizing M with
  | nil => rfl
  | cons x rest ih =>
    unfold applyWrites at ih ⊢
    rw [List.foldl_cons, ih _ (fun y hy => apart y (List.mem_cons_of_mem _ hy))]
    obtain ⟨h1, h2⟩ := apart x (List.mem_cons_self)
    exact write64_readSized_of_disjoint M hwb h1 h2

/-- `PartialEq` on `(u32, i64)` is equality. -/
theorem pair_eq_true {p q : Std.U32 × Std.I64}
    (h : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqI64 p q = ok true) :
    p = q := by
  unfold Pair.Insts.CoreCmpPartialEqPair.eq at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [core.cmp.PartialEqU32, liftFun2] at hf
  split at h
  · simp only [core.cmp.PartialEqI64, liftFun2] at h
    have e1 := Result.ok_injective hf
    have e2 := Result.ok_injective h
    rename_i hft
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp_all
  · okc h

/-- **The region premise** (`REGION-APART`, from `MachEv.Separated` / `OffSeparated` through
`MachRel`, not a walk premise): two byte ranges that `region_of` places in different known regions
(the bounded stack, the process context, a term object or the fresh young heap) are apart. -/
def RegionApart (ρ : Std.U32 → BitVec 64) (ar : Arena) (st : certcheck_mach.MState) : Prop :=
  ∀ (a b : Std.U32) (wa wb : Std.U8) (ra rb : Std.U8), 0 < wa.val → 0 < wb.val →
    certcheck_mach.region_of ar st a wa = ok ra → certcheck_mach.region_of ar st b wb = ok rb →
    ra ≠ certcheck_mach.RG_NONE → rb ≠ certcheck_mach.RG_NONE → ra ≠ rb →
    ByteApart (ρ a) wa.val (ρ b) wb.val

private theorem write64_read64_self' (m : BeamcProofs.Sim.Memory) (p : BitVec 64) :
    m.write64 p (m.read64 p) = m := by
  unfold BeamcProofs.Sim.Memory.write64
  have step : ∀ i ∈ List.range 8,
      Function.update m (p + BitVec.ofNat 64 i) ((m.read64 p).extractLsb' (8 * i) 8) = m := by
    intro i hi
    rw [List.mem_range] at hi
    apply Function.update_eq_self_iff.mpr
    unfold BeamcProofs.Sim.Memory.read64
    generalize hb0 : m p = b0
    generalize hb1 : m (p + 1) = b1
    generalize hb2 : m (p + 2) = b2
    generalize hb3 : m (p + 3) = b3
    generalize hb4 : m (p + 4) = b4
    generalize hb5 : m (p + 5) = b5
    generalize hb6 : m (p + 6) = b6
    generalize hb7 : m (p + 7) = b7
    interval_cases i
    · rw [show p + BitVec.ofNat 64 0 = p by simp, hb0]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 1 = 1 by rfl, hb1]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 2 = 2 by rfl, hb2]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 3 = 3 by rfl, hb3]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 4 = 4 by rfl, hb4]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 5 = 5 by rfl, hb5]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 6 = 6 by rfl, hb6]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 7 = 7 by rfl, hb7]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  have gen : ∀ l : List Nat, (∀ i ∈ l,
      Function.update m (p + BitVec.ofNat 64 i) ((m.read64 p).extractLsb' (8 * i) 8) = m) →
      l.foldl (fun bytes i =>
        Function.update bytes (p + BitVec.ofNat 64 i) ((m.read64 p).extractLsb' (8 * i) 8)) m = m := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro h
      simp only [List.foldl_cons]
      rw [h i (by simp)]
      exact ih (fun j hj => h j (by simp [hj]))
  exact gen _ step

/-- Writes of words already in memory leave it (an entry-memory fact holds in the entry memory,
#1754 `mem_facts`). -/
theorem applyWrites_facts (M : Memory) (ws : List Write)
    (hold : ∀ x ∈ ws, M.read64 (ρ x.1) = ρ x.2.2) : applyWrites ρ M ws = M := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    unfold applyWrites at ih ⊢
    rw [List.foldl_cons, ← hold x (by simp), write64_read64_self']
    exact ih (fun y hy => hold y (by simp [hy]))

variable (ρ) in
/-- The facts of `st` (its first `mem_facts` entries) hold in `M`. -/
def FactsHold (st : certcheck_mach.MState) (M : Memory) : Prop :=
  ∀ j (hj : j < st.mem.val.length), j < st.mem_facts.val →
    M.read64 (ρ st.mem.val[j].1) = ρ st.mem.val[j].2.2

theorem facts_take {st : certcheck_mach.MState} {M : Memory} (hf : FactsHold ρ st M) :
    applyWrites ρ M (st.mem.val.take st.mem_facts.val) = M := by
  apply applyWrites_facts
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take]
  simp at hj
  exact hf j hj.2 hj.1

/-- **`disjoint_in` is sound** under the region premise. -/
theorem disjoint_in_sound {ar : Arena} {st : certcheck_mach.MState} (val : AddrVal ρ ar)
    (reg : RegionApart ρ ar st)
    {a b : Std.U32} {wa wb : Std.U8} (pa : 0 < wa.val) (pb : 0 < wb.val)
    (h : certcheck_mach.disjoint_in ar st a wa b wb = ok true) :
    ByteApart (ρ a) wa.val (ρ b) wb.val := by
  unfold certcheck_mach.disjoint_in at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ra, hra, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨rb, hrb, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases h1 : ra = certcheck_mach.RG_NONE
    · simp [h1] at h
    by_cases h2 : rb = certcheck_mach.RG_NONE
    · simp [h1, h2] at h
    simp [h1, h2] at h
    exact reg a b wa wb ra rb pa pb hra hrb h1 h2 (fun e => h (by rw [e]))
  · exact disjoint_sound val hb1

/-- Split the path's writes at `s`: the writes from `s` on apart from the read leave it. -/
theorem read_split (M : Memory) (ws : List Write) (s : Nat) (B : BitVec 64) {wb : Nat}
    (hwb : wb = 1 ∨ wb = 2 ∨ wb = 4 ∨ wb = 8)
    (apart : ∀ x ∈ ws.drop s, ByteApart (ρ x.1) 8 B wb) :
    (applyWrites ρ M ws).readSized B wb = (applyWrites ρ M (ws.take s)).readSized B wb := by
  have split := List.take_append_drop s ws
  calc (applyWrites ρ M ws).readSized B wb
      = (applyWrites ρ M (ws.take s ++ ws.drop s)).readSized B wb := by rw [split]
    _ = (applyWrites ρ (applyWrites ρ M (ws.take s)) (ws.drop s)).readSized B wb := by
        unfold applyWrites; rw [List.foldl_append]
    _ = (applyWrites ρ M (ws.take s)).readSized B wb :=
        readSized_applyWrites_apart _ _ _ hwb apart

/-- **The meaning of `mem_read`'s scan**: on a found write, the word of the path memory at the
read's address is the written word; with every write apart, it is the entry memory's word. The
first `mem_facts` entries are facts about the entry memory (#1754): they hold in `M` (`facts`),
so the scan does not test them. -/
theorem mem_read_sem {ar : Arena} (val : AddrVal ρ ar)
    {st : certcheck_mach.MState} (reg : RegionApart ρ ar st) {addr : Std.U32} {out : Std.U32}
    {dn : Bool}
    (h : certcheck_mach.mem_read_loop ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo
      st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr 8#u8
      (alloc.vec.Vec.len st.mem) ssa_sym.sym.NONE false = ok (out, dn))
    (all8 : ∀ x ∈ st.mem.val, x.2.1 = 8#u8) (M : Memory) (facts : FactsHold ρ st M) :
    (dn = true → out ≠ ssa_sym.sym.NONE →
      (applyWrites ρ M st.mem.val).read64 (ρ addr) = ρ out) ∧
    (dn = false → (applyWrites ρ M st.mem.val).read64 (ρ addr) = M.read64 (ρ addr)) := by
  have spec := mem_read_loop_spec h
  have apartOf : ∀ x ∈ st.mem.val, certcheck_mach.disjoint_in ar st x.1 x.2.1 addr 8#u8 = ok true →
      ByteApart (ρ x.1) 8 (ρ addr) 8 := by
    intro x hx hd
    have := disjoint_in_sound val reg (by rw [all8 x hx]; decide) (by decide) hd
    rw [all8 x hx] at this
    simpa using this
  -- writes from `s` on, all at or past `lo` and past the facts, are apart from the read
  have dropApart : ∀ lo s, lo ≤ s → st.mem_facts.val ≤ s → Disj ar st st.mem.val addr 8#u8 lo →
      ∀ x ∈ st.mem.val.drop s, ByteApart (ρ x.1) 8 (ρ addr) 8 := by
    intro lo s hls hfs hdisj x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    have hj' : s + j < st.mem.val.length := by simp at hj; omega
    exact apartOf _ (List.getElem_mem hj') (hdisj _ hj' (by omega) (by omega))
  have h8 : (8 : Nat) = 1 ∨ (8 : Nat) = 2 ∨ (8 : Nat) = 4 ∨ (8 : Nat) = 8 := by decide
  refine ⟨fun hd hne => ?_, fun hd => ?_⟩
  · obtain ⟨k, hk, hout, ⟨hw, hsame⟩, hdisj⟩ := spec.1 hd hne
    have addrEq : ρ st.mem.val[k].1 = ρ addr := by
      rcases hsame with e | ⟨p, p1, hp, hp1, heq⟩
      · rw [e]
      · have := pair_eq_true heq
        subst this
        obtain ⟨b0, k0⟩ := p
        rw [base_off_sound val hp, base_off_sound val hp1]
    by_cases hkf : k < st.mem_facts.val
    · -- a fact: the writes past the facts are apart, the facts leave `M`, and the fact holds
      show (applyWrites ρ M st.mem.val).readSized (ρ addr) 8 = ρ out
      rw [read_split M st.mem.val st.mem_facts.val (ρ addr) h8
        (dropApart (k + 1) st.mem_facts.val (by omega) (le_refl _) hdisj), facts_take facts]
      show M.read64 (ρ addr) = ρ out
      rw [← addrEq, facts k hk hkf, hout]
    · have htake : st.mem.val.take (k + 1) = st.mem.val.take k ++ [st.mem.val[k]] := by
        rw [List.take_succ, List.getElem?_eq_getElem hk]; rfl
      show (applyWrites ρ M st.mem.val).readSized (ρ addr) 8 = ρ out
      rw [read_split M st.mem.val (k + 1) (ρ addr) h8
        (dropApart (k + 1) (k + 1) (le_refl _) (by omega) hdisj), htake]
      unfold applyWrites
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hout, ← addrEq]
      exact Memory.read64_write64_same _ _ _
  · obtain ⟨-, hdisj⟩ := spec.2 hd
    show (applyWrites ρ M st.mem.val).readSized (ρ addr) 8 = M.readSized (ρ addr) 8
    rw [read_split M st.mem.val st.mem_facts.val (ρ addr) h8
      (dropApart 0 st.mem_facts.val (Nat.zero_le _) (le_refl _) hdisj), facts_take facts]

/-- **`mem_read` at any read width** (`1 / 2 / 4 / 8`), all writes 8 bytes: a found write has the
read's width, so the read is 8 bytes and gives the written word; with every write past the facts
apart the read is the entry memory's. -/
theorem mem_read_sem_w {ar : Arena} (val : AddrVal ρ ar)
    {st : certcheck_mach.MState} (reg : RegionApart ρ ar st) {addr : Std.U32} {wd : Std.U8}
    {out : Std.U32} {dn : Bool}
    (h : certcheck_mach.mem_read_loop ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo
      st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr wd
      (alloc.vec.Vec.len st.mem) ssa_sym.sym.NONE false = ok (out, dn))
    (all8 : ∀ x ∈ st.mem.val, x.2.1 = 8#u8)
    (hwd : wd.val = 1 ∨ wd.val = 2 ∨ wd.val = 4 ∨ wd.val = 8) (M : Memory) (facts : FactsHold ρ st M) :
    (dn = true → out ≠ ssa_sym.sym.NONE →
      wd = 8#u8 ∧ (applyWrites ρ M st.mem.val).read64 (ρ addr) = ρ out) ∧
    (dn = false →
      (applyWrites ρ M st.mem.val).readSized (ρ addr) wd.val = M.readSized (ρ addr) wd.val) := by
  have spec := mem_read_loop_spec h
  refine ⟨fun hd hne => ?_, fun hd => ?_⟩
  · obtain ⟨k, hk, -, ⟨hw, -⟩, -⟩ := spec.1 hd hne
    have h8 : wd = 8#u8 := by rw [← hw]; exact all8 _ (List.getElem_mem hk)
    subst h8
    exact ⟨rfl, (mem_read_sem val reg h all8 M facts).1 hd hne⟩
  · obtain ⟨-, hdisj⟩ := spec.2 hd
    have hall : ∀ x ∈ st.mem.val.drop st.mem_facts.val, ByteApart (ρ x.1) 8 (ρ addr) wd.val := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      have hj' : st.mem_facts.val + j < st.mem.val.length := by simp at hj; omega
      have := disjoint_in_sound val reg (by rw [all8 _ (List.getElem_mem hj')]; decide)
        (by omega) (hdisj _ hj' (Nat.zero_le _) (by omega))
      rw [all8 _ (List.getElem_mem hj')] at this
      simpa using this
    rw [read_split M st.mem.val st.mem_facts.val (ρ addr) hwd hall, facts_take facts]

end BeamcProofs.CertCheck.MemReadSem
