import BeamcProofs.RouteB.Checker.PropCodeOf
import BeamcProofs.RouteB.E2.CsrSlotsExtracted

/-!
# The code after the runtime's addition or subtraction (ARITH-CALL-RUN)

A term `+` or `-` is `CallRt BifAdd` / `BifSub`, then its window (`SegprodTrace.ArithWindow`: the answer moved to a free
register, the saved registers reloaded), then `CmpRI r, NV` and `Jcc Eq propagate`. Where the runtime threw, the target
runs all of it into the propagation block. `arith_code`: it is a `CutUnwind.RunCode`, whose check reads the answer.

* `runCode_cons`: one more op before a code; `Win`: a part of the window with what follows it.
* `fails_out_inv`: what the producer checked at the call (`fails_out`): the block, and that the window writes no pinned
  register.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ArithCode

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodSound (imm_cast_bv)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CallChecks (tailPcs propCode_tail tailPcs_length tailPcs_get)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (BlockOp)
open BeamcProofs.RouteB.Checker.PropCodeOf (CodeFacts block_of nv_bv)
open BeamcProofs.Ssa (bind_eq_ok add1_ok vidx_ok)
open BeamcProofs.Sim

variable {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List beamc_core.mach.MachOp}

/-! ## One more op before a code -/

theorem loads_cons {a j : Nat} {pcs : List Nat} (h : Loads ops pcs j) : Loads ops (a :: pcs) (j + 1) := by
  obtain ⟨m, hm, hle, d, imm, h⟩ := h
  exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_le_succ hle, d, imm, h⟩

theorem carries_cons {a j r : Nat} {v : BitVec 64} {pcs : List Nat} (h : Carries ops (a :: pcs) (j + 1) r v) :
    Carries ops pcs j r v := by
  generalize hm : j + 1 = m at h
  induction h generalizing j with
  | cmp h1 h2 =>
    subst hm
    exact .cmp (by simpa using h1) h2
  | move h1 h2 _ ih =>
    subst hm
    exact .move (by simpa using h1) h2 (ih rfl)
  | load h1 h2 _ ih =>
    subst hm
    exact .load (by simpa using h1) h2 (ih rfl)

/-- **One more op before a code.** -/
theorem runCode_cons {a b : Nat} {pcs : List Nat} (h : RunCode arch prog g ops pcs) (h0 : pcs[0]? = some b)
    (o : RunOp arch prog g ops a b)
    (hj : ∀ l, ops[b]? = some (.Jcc .Eq l) → ∃ (c : U8) (imm : I32), ops[a]? = some (.CmpRI c imm))
    (hw : ∀ op, ops[b]? = some op → IsWin op → ∃ o, ops[a]? = some o ∧ IsMove o)
    (hp : ∀ r v, Carries ops pcs 0 r v → Passes ops a r)
    (hl : ∀ op, ops[a]? = some op → IsMove op → Loads ops pcs 0)
    (hh : ∀ d : U8, ((∃ s, ops[a]? = some (.MovRR d s)) ∨ ∃ b o, ops[a]? = some (.Load d b o)) →
      d.val ≠ arch.heapReg)
    (hf : ∀ d : U8, ((∃ s, ops[a]? = some (.MovRR d s)) ∨ ∃ b o, ops[a]? = some (.Load d b o)) →
      d.val ≠ arch.spReg ∧ (d.val ∈ arch.csrs → d.val ∈ prog.saved arch g))
    (ho : ∀ m (hm : m < pcs.length) f f', ops[a]? = some (.FrameExit f) → ops[pcs[m]]? ≠ some (.FrameExit f')) :
    RunCode arch prog g ops (a :: pcs) := by
  obtain ⟨p0, st, ⟨last, hla, hr⟩, cj, cw, cp, cl, ch, cf, co⟩ := h
  have e0 : pcs[0]'p0 = b := (List.getElem?_eq_some_iff.mp h0).2
  have hl' : (a :: pcs).getLast? = some last := by
    cases pcs with
    | nil => exact absurd p0 (Nat.lt_irrefl 0)
    | cons c t => rw [List.getLast?_cons_cons]; exact hla
  refine ⟨Nat.succ_pos _, ?_, ⟨last, hl', hr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | k) hk
    · have h1 : RunOp arch prog g ops a (pcs[0]'p0) := by rw [e0]; exact o
      exact h1
    · exact st k (Nat.lt_of_succ_lt_succ hk)
  · rintro (_ | k) hk l h
    · have h1 : ops[pcs[0]'p0]? = some (.Jcc .Eq l) := h
      rw [e0] at h1
      exact hj l h1
    · exact cj k (Nat.lt_of_succ_lt_succ hk) l h
  · rintro (_ | k) hk op h hop
    · have h1 : ops[pcs[0]'p0]? = some op := h
      rw [e0] at h1
      exact hw op h1 hop
    · exact cw k (Nat.lt_of_succ_lt_succ hk) op h hop
  · rintro (_ | k) hk r v h
    · exact hp r v (carries_cons h)
    · exact cp k (Nat.lt_of_succ_lt_succ hk) r v (carries_cons h)
  · rintro (_ | k) hk op h hop
    · exact loads_cons (hl op h hop)
    · exact loads_cons (cl k (Nat.lt_of_succ_lt_succ hk) op h hop)
  · rintro (_ | k) hk d h
    · exact hh d h
    · exact ch k (Nat.lt_of_succ_lt_succ hk) d h
  · rintro (_ | k) hk d h
    · exact hf d h
    · exact cf k (Nat.lt_of_succ_lt_succ hk) d h
  · rintro (_ | k) (_ | m) hk hm hkm f f' hf1 hf2
    · omega
    · exact ho m (Nat.lt_of_succ_lt_succ hm) f f' hf1 hf2
    · omega
    · exact co k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f f' hf1 hf2

/-! ## The window -/

/-- **A part of the window with what follows it**, from op `b`: `n` steps, a code that loads the non-value, whose first
op is no `Jcc` and whose check reads `r`. -/
def Win (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List beamc_core.mach.MachOp) (b n r : Nat) : Prop :=
  ∃ pcs : List Nat, RunCode arch prog g ops pcs ∧ pcs[0]? = some b ∧ pcs.length = n ∧ Loads ops pcs 0 ∧
    (∀ l, ops[b]? ≠ some (.Jcc .Eq l)) ∧ ∀ r' v, Carries ops pcs 0 r' v → r' = r ∧ v = MachEv.theNonValue

/-- A reload before it, of another register. -/
theorem Win.load {b n r : Nat} (h : Win arch prog g ops (b + 1) n r) {d s : U8} {o : I32}
    (hop : ops[b]? = some (.Load d s o)) (hd : d.val ≠ r)
    (hf : d.val ≠ arch.heapReg ∧ d.val ≠ arch.spReg ∧ (d.val ∈ arch.csrs → d.val ∈ prog.saved arch g)) :
    Win arch prog g ops b (n + 1) r := by
  obtain ⟨pcs, hc, h0, hn, hl, hj, hr⟩ := h
  refine ⟨b :: pcs, runCode_cons hc h0 (.inr ⟨_, hop, .load, rfl⟩) (fun l h => absurd h (hj l))
    (fun _ _ _ => ⟨_, hop, trivial⟩) (fun r' v h => ?_) (fun _ _ _ => hl) (fun d' h => ?_) (fun d' h => ?_)
    (fun _ _ f _ hx => by rw [hop] at hx; cases hx), rfl,
    by rw [List.length_cons, hn], ?_, fun l h => (by rw [hop] at h; cases h), fun r' v h => ?_⟩
  · obtain ⟨rfl, -⟩ := hr r' v h
    exact .inr ⟨_, _, _, hop, hd⟩
  · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [hop] at h
      cases h
    · rw [hop] at h
      cases h
      exact hf.1
  · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [hop] at h
      cases h
    · rw [hop] at h
      cases h
      exact hf.2
  · obtain ⟨m, hm, -, d', imm, h⟩ := loads_cons (a := b) hl
    exact ⟨m, hm, Nat.zero_le _, d', imm, h⟩
  · generalize hz : (0 : Nat) = z at h
    cases h with
    | cmp h1 h2 =>
      subst hz
      cases Option.some.inj h1
      rw [hop] at h2
      cases h2
    | move h1 h2 _ =>
      subst hz
      cases Option.some.inj h1
      rw [hop] at h2
      cases h2
    | load _ _ h3 =>
      subst hz
      exact hr r' v (carries_cons h3)

/-- The answer's move before it. -/
theorem Win.move {b n r : Nat} (h : Win arch prog g ops (b + 1) n r) {d s : U8} (hop : ops[b]? = some (.MovRR d s))
    (hd : d.val = r)
    (hf : d.val ≠ arch.heapReg ∧ d.val ≠ arch.spReg ∧ (d.val ∈ arch.csrs → d.val ∈ prog.saved arch g)) :
    Win arch prog g ops b (n + 1) s.val := by
  obtain ⟨pcs, hc, h0, hn, hl, hj, hr⟩ := h
  refine ⟨b :: pcs, runCode_cons hc h0 (.inr ⟨_, hop, .move, rfl⟩) (fun l h => absurd h (hj l))
    (fun _ _ _ => ⟨_, hop, trivial⟩) (fun r' v h => ?_) (fun _ _ _ => hl) (fun d' h => ?_) (fun d' h => ?_)
    (fun _ _ f _ hx => by rw [hop] at hx; cases hx), rfl,
    by rw [List.length_cons, hn], ?_, fun l h => (by rw [hop] at h; cases h), fun r' v h => ?_⟩
  · obtain ⟨rfl, -⟩ := hr r' v h
    exact .inl ⟨_, _, hop, hd⟩
  · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [hop] at h
      cases h
      exact hf.1
    · rw [hop] at h
      cases h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [hop] at h
      cases h
      exact hf.2
    · rw [hop] at h
      cases h
  · obtain ⟨m, hm, -, d', imm, h⟩ := loads_cons (a := b) hl
    exact ⟨m, hm, Nat.zero_le _, d', imm, h⟩
  · generalize hz : (0 : Nat) = z at h
    cases h with
    | cmp h1 h2 =>
      subst hz
      cases Option.some.inj h1
      rw [hop] at h2
      cases h2
    | move h1 h2 h3 =>
      subst hz
      cases Option.some.inj h1
      rw [hop] at h2
      cases h2
      exact ⟨rfl, (hr _ v (carries_cons h3)).2⟩
    | load h1 h2 _ =>
      subst hz
      cases Option.some.inj h1
      rw [hop] at h2
      cases h2

/-- **The check and the propagation block**: `CmpRI r, NV` at `b`, `Jcc Eq l` after it, `l` at `lp`, block ops up to the
`Ret` at `i2`. -/
theorem win_check {b lp i2 : Nat} {r : U8} {imm : I32} {l : U32} (hcmp : ops[b]? = some (.CmpRI r imm))
    (himm : imm.bv.signExtend 64 = MachEv.theNonValue) (hjcc : ops[b + 1]? = some (.Jcc .Eq l)) (hl : LabelAt ops l lp)
    (hu : ∀ k', LabelAt ops l k' → k' = lp) (hle : lp ≤ i2)
    (hblk : ∀ j, lp ≤ j → j < i2 → ∃ op, ops[j]? = some op ∧ BlockOp arch prog g op) (hret : ops[i2]? = some .Ret)
    (once : PopsOnce ops lp i2)
    (hload : ∃ m d imm, lp ≤ m ∧ m ≤ i2 ∧ ops[m]? = some (.MovRI d imm)) :
    Win arch prog g ops b (i2 + 1 - lp + 2) r.val := by
  obtain ⟨pc, h0, nj, nc⟩ := propCode_tail hle hblk hret once
  have hlen := tailPcs_length lp i2
  obtain ⟨m, dm, im, hm1, hm2, hm⟩ := hload
  have lt : Loads ops (tailPcs lp i2) 0 :=
    ⟨m - lp, by omega, Nat.zero_le _, dm, im, by
      rw [tailPcs_get (by omega), show lp + (m - lp) = m by omega]
      exact hm⟩
  -- the `Jcc`
  have c1 : RunCode arch prog g ops ((b + 1) :: tailPcs lp i2) := by
    refine runCode_cons pc.run h0 (.inl (.jcc hjcc hl hu)) (fun l' h => absurd h (nj _ l')) (fun op h hw => ?_)
      (fun r' v h => ?_) (fun op h hm => ?_) (fun d h => ?_) (fun d h => ?_)
      (fun _ _ f _ hx => by rw [hjcc] at hx; cases hx)
    · exfalso
      have hlab : ops[lp]? = some (.Label l) := hl
      rw [hlab] at h
      cases h
      exact hw
    · obtain ⟨-, a, imm', h, -⟩ := pc.carries_zero h0 h
      exact absurd h (nc a imm')
    · rw [hjcc] at h
      cases h
      exact hm.elim
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hjcc] at h; cases h)
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hjcc] at h; cases h)
  -- the `CmpRI`
  have nwin : ∀ op, ops[b + 1]? = some op → ¬ IsWin op := by
    intro op h
    rw [hjcc] at h
    cases h
    exact id
  have c2 : RunCode arch prog g ops (b :: (b + 1) :: tailPcs lp i2) := by
    refine runCode_cons c1 rfl (.inr ⟨_, hcmp, .check himm, rfl⟩) (fun _ _ => ⟨_, _, hcmp⟩)
      (fun op h hw => absurd hw (nwin op h)) (fun r' v h => ?_) (fun op h hm => ?_) (fun d h => ?_) (fun d h => ?_)
      (fun _ _ f _ hx => by rw [hcmp] at hx; cases hx)
    · obtain ⟨p, op, h1, h2, h3⟩ := h.isWin
      cases Option.some.inj h1
      exact absurd h3 (nwin op h2)
    · rw [hcmp] at h
      cases h
      exact hm.elim
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hcmp] at h; cases h)
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hcmp] at h; cases h)
  refine ⟨_, c2, rfl, by simp only [List.length_cons]; omega, ?_, fun l' h => (by rw [hcmp] at h; cases h),
    fun r' v h => ?_⟩
  · obtain ⟨n, hn, -, d', im', h⟩ := loads_cons (a := b) (loads_cons (a := b + 1) lt)
    exact ⟨n, hn, Nat.zero_le _, d', im', h⟩
  · generalize hz : (0 : Nat) = z at h
    cases h with
    | cmp h1 h2 =>
      subst hz
      cases Option.some.inj h1
      rw [hcmp] at h2
      cases h2
      exact ⟨rfl, himm⟩
    | move h1 h2 _ =>
      subst hz
      cases Option.some.inj h1
      rw [hcmp] at h2
      cases h2
    | load h1 h2 _ =>
      subst hz
      cases Option.some.inj h1
      rw [hcmp] at h2
      cases h2

/-! ## From the producer's window -/

/-- The immediate of a folded arithmetic check is the non-value. -/
theorem window_imm {imm : I32} (h : ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧
    lift (IScalar.hcast .U64 i1) = ok abi.TERM_THE_NON_VALUE) : imm.bv.signExtend 64 = MachEv.theNonValue := by
  obtain ⟨i1, h1, h2⟩ := h
  rw [← imm_cast_bv h1 h2]
  exact nv_bv

/-- An op of the window: a move, a reload, the compare or the branch. -/
theorem window_op {cret : U8} {k q : Nat} {l : U32} (w : ArithWindow ops cret k q l) {i : Nat} (h1 : k < i)
    (h2 : i ≤ q) : ∃ op, ops[i]? = some op ∧ ((∃ d s, op = .MovRR d s) ∨ (∃ d b o, op = .Load d b o) ∨
      (∃ r imm, op = .CmpRI r imm) ∨ ∃ l, op = .Jcc .Eq l) := by
  obtain ⟨i0, r, imm, start, hle, loads, hcmp, -, hjcc⟩ := w
  rcases Nat.lt_or_ge i i0 with h | h
  · rcases start with ⟨rfl, -⟩ | ⟨rfl, hm⟩
    · omega
    · obtain rfl : i = k + 1 := by omega
      exact ⟨_, hm, .inl ⟨_, _, rfl⟩⟩
  rcases Nat.lt_or_ge (i + 1) q with h3 | h3
  · obtain ⟨d, b, o, ho, -⟩ := loads i h h3
    exact ⟨_, ho, .inr (.inl ⟨_, _, _, rfl⟩)⟩
  rcases Nat.lt_or_ge i q with h4 | h4
  · obtain rfl : i = q - 1 := by omega
    exact ⟨_, hcmp, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
  · obtain rfl : i = q := by omega
    exact ⟨_, hjcc, .inr (.inr (.inr ⟨_, rfl⟩))⟩

/-- **The check and a propagation `PropCode`**: `CmpRI r, NV` at `b`, `Jcc Eq l` after it, `l` at `lp`,
`bpcs` a `PropCode` starting at `lp` that loads the non-value. -/
theorem win_check_pc {b lp : Nat} {bpcs : List Nat} {r : U8} {imm : I32} {l : U32}
    (hcmp : ops[b]? = some (.CmpRI r imm))
    (himm : imm.bv.signExtend 64 = MachEv.theNonValue) (hjcc : ops[b + 1]? = some (.Jcc .Eq l)) (hl : LabelAt ops l lp)
    (hu : ∀ k', LabelAt ops l k' → k' = lp) (pc : PropCode arch prog g ops bpcs) (h0 : bpcs[0]? = some lp)
    (lt : Loads ops bpcs 0) :
    Win arch prog g ops b (bpcs.length + 2) r.val := by
  have nj : ∀ c l', ops[lp]? ≠ some (.Jcc c l') := fun c l' h => by rw [hl] at h; cases h
  have nc : ∀ r' imm', ops[lp]? ≠ some (.CmpRI r' imm') := fun r' imm' h => by rw [hl] at h; cases h
  have c1 : RunCode arch prog g ops ((b + 1) :: bpcs) := by
    refine runCode_cons pc.run h0 (.inl (.jcc hjcc hl hu)) (fun l' h => absurd h (nj _ l')) (fun op h hw => ?_)
      (fun r' v h => ?_) (fun op h hm => ?_) (fun d h => ?_) (fun d h => ?_)
      (fun _ _ f _ hx => by rw [hjcc] at hx; cases hx)
    · exfalso
      have hlab : ops[lp]? = some (.Label l) := hl
      rw [hlab] at h
      cases h
      exact hw
    · obtain ⟨-, a, imm', h, -⟩ := pc.carries_zero h0 h
      exact absurd h (nc a imm')
    · rw [hjcc] at h
      cases h
      exact hm.elim
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hjcc] at h; cases h)
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hjcc] at h; cases h)
  have nwin : ∀ op, ops[b + 1]? = some op → ¬ IsWin op := by
    intro op h
    rw [hjcc] at h
    cases h
    exact id
  have c2 : RunCode arch prog g ops (b :: (b + 1) :: bpcs) := by
    refine runCode_cons c1 rfl (.inr ⟨_, hcmp, .check himm, rfl⟩) (fun _ _ => ⟨_, _, hcmp⟩)
      (fun op h hw => absurd hw (nwin op h)) (fun r' v h => ?_) (fun op h hm => ?_) (fun d h => ?_) (fun d h => ?_)
      (fun _ _ f _ hx => by rw [hcmp] at hx; cases hx)
    · obtain ⟨p, op, h1, h2, h3⟩ := h.isWin
      cases Option.some.inj h1
      exact absurd h3 (nwin op h2)
    · rw [hcmp] at h
      cases h
      exact hm.elim
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hcmp] at h; cases h)
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [hcmp] at h; cases h)
  refine ⟨_, c2, rfl, by simp only [List.length_cons], ?_, fun l' h => (by rw [hcmp] at h; cases h),
    fun r' v h => ?_⟩
  · obtain ⟨n, hn, -, d', im', h⟩ := loads_cons (a := b) (loads_cons (a := b + 1) lt)
    exact ⟨n, hn, Nat.zero_le _, d', im', h⟩
  · generalize hz : (0 : Nat) = z at h
    cases h with
    | cmp h1 h2 =>
      subst hz
      cases Option.some.inj h1
      rw [hcmp] at h2
      cases h2
      exact ⟨rfl, himm⟩
    | move h1 h2 _ =>
      subst hz
      cases Option.some.inj h1
      rw [hcmp] at h2
      cases h2
    | load h1 h2 _ =>
      subst hz
      cases Option.some.inj h1
      rw [hcmp] at h2
      cases h2

/-- **The code after an arithmetic call at `k`** whose window the producer took, with the check at `q` and the propagation
block at `l`: the check reads the answer. `free`: the window writes no heap register. -/
theorem arith_code {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (F : CodeFacts arch prog g p mf) {k q : Nat} {l : U32} (w : ArithWindow mf.ops.val p.ri.cret k q l)
    (hprop : mach_verify.segprod.prop_block p mf l = ok true)
    (free : ∀ i, k < i → i < q → ∀ d : U8, ((∃ s, mf.ops.val[i]? = some (.MovRR d s)) ∨
      ∃ b o, mf.ops.val[i]? = some (.Load d b o)) →
      d.val ≠ arch.heapReg ∧ d.val ≠ arch.spReg ∧ (d.val ∈ arch.csrs → d.val ∈ prog.saved arch g)) :
    ∃ pcs : List Nat, pcs.length ≤ 4 * mf.ops.val.length + 3 ∧ RunCode arch prog g mf.ops.val pcs ∧
      pcs[0]? = some (k + 1) ∧ (∀ l, mf.ops.val[k + 1]? ≠ some (.Jcc .Eq l)) ∧
      ∀ r v, Carries mf.ops.val pcs 0 r v → r = arch.retReg ∧ v = MachEv.theNonValue := by
  have wop := fun i => window_op w (i := i)
  obtain ⟨i0, r, imm, start, hle, loads, hcmp, conv, hjcc⟩ := w
  obtain ⟨lp, bpcs, hl, hblen, hpc, hb0, hld, -⟩ := block_of F (F.jump _ l (.inr ⟨_, hjcc⟩)) hprop
  have hq := (List.getElem?_eq_some_iff.mp hjcc).1
  have w0 : Win arch prog g mf.ops.val (q - 1) (bpcs.length + 2) r.val :=
    win_check_pc hcmp (window_imm conv) (by rw [show q - 1 + 1 = q by omega]; exact hjcc) hl
      (fun k' h' => F.uniq l _ _ h' hl) hpc hb0 hld
  -- the reloads, backwards
  have w1 : ∀ t, i0 + t ≤ q - 1 → Win arch prog g mf.ops.val (q - 1 - t) (bpcs.length + 2 + t) r.val := by
    intro t
    induction t with
    | zero => exact fun _ => w0
    | succ t ih =>
      intro ht
      obtain ⟨d', b, o, ho, hne⟩ := loads (q - 1 - (t + 1)) (by omega) (by omega)
      have h := ih (by omega)
      rw [show q - 1 - t = q - 1 - (t + 1) + 1 by omega] at h
      exact h.load ho (fun e => hne (UScalar.eq_of_val_eq e)) (free _ (by omega) (by omega) d' (.inr ⟨b, o, ho⟩))
  have w2 := w1 (q - 1 - i0) (by omega)
  rw [show q - 1 - (q - 1 - i0) = i0 by omega] at w2
  obtain ⟨n, hn, pcs, hc, h0, hlen, -, hj, hr⟩ : ∃ n, n ≤ 4 * mf.ops.val.length + 3 ∧
      Win arch prog g mf.ops.val (k + 1) n p.ri.cret.val := by
    rcases start with ⟨rfl, rfl⟩ | ⟨rfl, hmv⟩
    · exact ⟨_, by omega, w2⟩
    · exact ⟨_, by omega, w2.move hmv rfl (free _ (by omega) (by omega) r (.inl ⟨_, hmv⟩))⟩
  exact ⟨pcs, by omega, hc, h0, hj, fun r' v h => ⟨(hr r' v h).1.trans F.cret, (hr r' v h).2⟩⟩

/-! ## What the producer checked at the call -/

section Leaves
variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}

/-- A register a function may leave with any word is not the heap register. -/
theorem free_reg_heap {mask r : U8} (h : mach_verify.segprod.free_reg p mask r = ok true) : r ≠ p.ri.heap := by
  unfold mach_verify.segprod.free_reg at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  · assumption

/-- A register a function may leave with any word is not the stack pointer. -/
theorem free_reg_sp {mask r : U8} (h : mach_verify.segprod.free_reg p mask r = ok true) : r ≠ p.ri.sp := by
  unfold mach_verify.segprod.free_reg at h
  split at h
  · cases Result.ok_injective h
  · assumption

open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation in
/-- A callee-saved register a function may leave with any word is saved in `mask`. -/
theorem free_reg_csr {mask r : U8} (h : mach_verify.segprod.free_reg p mask r = ok true)
    (hr : r.val ∈ MachEv.Arch.x86.csrs) : r.val ∈ MachEv.savedCsrs MachEv.Arch.x86.csrs mask.val := by
  have hcsr : mach_verify.segprod.is_x86_csr r = ok true := by
    simp only [MachEv.Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h
    · obtain rfl : r = 3#u8 := UScalar.eq_of_val_eq h
      rcases System.Platform.numBits_eq with hb | hb <;> (conv_lhs => cbv)
    · obtain rfl : r = 5#u8 := UScalar.eq_of_val_eq h
      rcases System.Platform.numBits_eq with hb | hb <;> (conv_lhs => cbv)
    · obtain rfl : r = 12#u8 := UScalar.eq_of_val_eq h
      rcases System.Platform.numBits_eq with hb | hb <;> (conv_lhs => cbv)
  unfold mach_verify.segprod.free_reg at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hcsr] at hb
  cases Result.ok_injective hb
  simp only [↓reduceIte] at h
  obtain ⟨slots, hslots, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, hspec⟩ := BeamcProofs.RouteB.E2.CsrSlots.csr_slots_of_eq_slotsSpec mask
  rw [hv] at hslots
  cases Result.ok_injective hslots
  have hloop : ∀ (saved : Bool) (k : Usize),
      mach_verify.segprod.free_reg_loop r slots saved k = ok true →
      saved = true ∨ ∃ j, k.val ≤ j ∧ ∃ q, slots.val[j]? = some q ∧ q.1.val = r.val := by
    intro saved k hl
    unfold mach_verify.segprod.free_reg_loop at hl
    refine BeamcProofs.Ssa.loop_ind _ (fun x => slots.val.length - x.2.val)
      (fun x => k.val ≤ x.2.val ∧
        (x.1 = true → saved = true ∨ ∃ j, k.val ≤ j ∧ j < x.2.val ∧ ∃ q, slots.val[j]? = some q ∧ q.1.val = r.val))
      (fun y => y = true → saved = true ∨ ∃ j, k.val ≤ j ∧ ∃ q, slots.val[j]? = some q ∧ q.1.val = r.val)
      ?_ (saved, k) true ?_ hl rfl
    · rintro ⟨sv, idx⟩ hI
      dsimp only at hI ⊢
      unfold mach_verify.segprod.free_reg_loop.body
      by_cases hlt : idx < alloc.vec.Vec.len slots
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · obtain ⟨⟨i1, i2⟩, hi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨r32, hr32, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨sv1, hsv1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨idx1, hidx1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          cases Result.ok_injective hx'
          have h1 := add1_ok _ _ hidx1
          obtain ⟨hlt', he⟩ := vidx_ok _ _ _ hi
          have hr32v : r32.val = r.val := by
            simp only [lift, Result.ok.injEq] at hr32
            subst hr32
            simp
          refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
          intro hsv1t
          split at hsv1
          · rename_i eq
            cases Result.ok_injective hsv1
            refine .inr ⟨idx.val, hI.1, by dsimp only; omega, (i1, i2), ?_, ?_⟩
            · rw [List.getElem?_eq_getElem hlt', ← he]
            · dsimp only; rw [eq, hr32v]
          · cases Result.ok_injective hsv1
            rcases hI.2 hsv1t with hs | ⟨j, hj1, hj2, q, hq, hqr⟩
            · exact .inl hs
            · exact .inr ⟨j, hj1, by dsimp only; omega, q, hq, hqr⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun y hy hy' => ?_, fun x' hx' => by cases Result.ok_injective hx'⟩
        cases Result.ok_injective hy
        rcases hI.2 hy' with hs | ⟨j, h1, -, q, hq, hr'⟩
        · exact .inl hs
        · exact .inr ⟨j, h1, q, hq, hr'⟩
    · exact ⟨Nat.le_refl _, fun hs => .inl hs⟩
  have hmem : ∃ q, q ∈ slots.val ∧ q.1.val = r.val := by
    rcases hloop false 0#usize h with hfalse | ⟨j, -, q, hq, hqr⟩
    · cases hfalse
    · exact ⟨q, List.mem_of_getElem? hq, hqr⟩
  obtain ⟨q, hq, hqr⟩ := hmem
  have hkeys : r.val ∈ (slots.val.map fun q => (q.1.val, q.2.val)).map Prod.fst := by
    exact List.mem_map.mpr ⟨(q.1.val, q.2.val), List.mem_map.mpr ⟨q, hq, rfl⟩, hqr⟩
  rw [hspec, BeamcProofs.RouteB.E2.CsrSlots.slotsSpec_keys] at hkeys
  exact hkeys

/-- **The ops of an accepted window write no heap register.** -/
theorem op_leaves_heap {mask : U8} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.op_leaves_regs p mask op = ok true) {d : U8}
    (hop : (∃ s, op = .MovRR d s) ∨ ∃ b o, op = .Load d b o) : d ≠ p.ri.heap := by
  unfold mach_verify.segprod.op_leaves_regs at h
  rcases hop with ⟨s, rfl⟩ | ⟨b, o, rfl⟩
  · exact free_reg_heap h
  · dsimp only at h
    split at h
    · cases Result.ok_injective h
    · exact free_reg_heap h

/-- **The ops of an accepted window write no heap register, no SP, and no unsaved CSR.** -/
theorem op_leaves_free {mask : U8} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.op_leaves_regs p mask op = ok true) {d : U8}
    (hop : (∃ s, op = .MovRR d s) ∨ ∃ b o, op = .Load d b o) :
    d ≠ p.ri.heap ∧ d ≠ p.ri.sp ∧
      (d.val ∈ MachEv.Arch.x86.csrs → d.val ∈ MachEv.savedCsrs MachEv.Arch.x86.csrs mask.val) := by
  unfold mach_verify.segprod.op_leaves_regs at h
  rcases hop with ⟨s, rfl⟩ | ⟨b, o, rfl⟩
  · exact ⟨free_reg_heap h, free_reg_sp h, free_reg_csr h⟩
  · dsimp only at h
    split at h
    · cases Result.ok_injective h
    · exact ⟨free_reg_heap h, free_reg_sp h, free_reg_csr h⟩

/-- `leaves_regs` accepting: every op of the range is one. -/
theorem leaves_regs_all {a b : Usize} (h : mach_verify.segprod.leaves_regs p mf a b = ok true) :
    ∀ i, a.val ≤ i → i < b.val → ∀ op, mf.ops.val[i]? = some op →
      mach_verify.segprod.op_leaves_regs p mf.saved_csr_mask op = ok true := by
  unfold mach_verify.segprod.leaves_regs mach_verify.segprod.leaves_regs_loop at h
  refine BeamcProofs.Ssa.loop_ind _ (fun x => b.val - x.2.val)
    (fun x => x.1 = true → ∀ i, a.val ≤ i → i < x.2.val → ∀ op, mf.ops.val[i]? = some op →
      mach_verify.segprod.op_leaves_regs p mf.saved_csr_mask op = ok true)
    (fun y => y = true → ∀ i, a.val ≤ i → i < b.val → ∀ op, mf.ops.val[i]? = some op →
      mach_verify.segprod.op_leaves_regs p mf.saved_csr_mask op = ok true)
    ?_ (true, a) true (fun _ i h1 h2 => absurd h2 (by show ¬ i < a.val; omega)) h rfl
  rintro ⟨o1, x⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.leaves_regs_loop.body
  split
  swap
  · rename_i hx
    have hx : ¬ x.val < b.val := hx
    refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
    · cases Result.ok_injective hy
      exact fun e i h1 h2 => hI e i h1 (by omega)
    · cases Result.ok_injective hx'
  rename_i hx
  have hx : x.val < b.val := hx
  refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
  · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    cases Result.ok_injective hy
  · obtain ⟨mo, hmo, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    obtain ⟨b1, hb1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    obtain ⟨o2, ho2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    obtain ⟨x1, hx1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
    cases Result.ok_injective hx'
    have hv := add1_ok _ _ hx1
    refine ⟨fun e i h1 h2 op hop => ?_, by dsimp only; omega⟩
    dsimp only at e h2
    subst e
    cases b1 with
    | false => cases Result.ok_injective ho2
    | true =>
      obtain rfl : o1 = true := Result.ok_injective ho2
      rcases Nat.lt_or_ge i x.val with h3 | h3
      · exact hI rfl i h1 h3 op hop
      · obtain rfl : i = x.val := by omega
        obtain ⟨hlt, e⟩ := vidx_ok _ _ _ hmo
        rw [List.getElem?_eq_getElem hlt, ← e] at hop
        cases hop
        exact hb1

/-- **What `fails_out` says of the window**: the branch goes to the propagation block, and no op before it writes the heap
register, SP, or an unsaved CSR. -/
theorem fails_out_inv {k q : Usize} (h : mach_verify.segprod.fails_out p mf k q = ok true) {l : U32}
    (hq : mf.ops.val[q.val]? = some (.Jcc .Eq l)) : mach_verify.segprod.prop_block p mf l = ok true ∧
      ∀ i, k.val < i → i < q.val → ∀ d : U8, ((∃ s, mf.ops.val[i]? = some (.MovRR d s)) ∨
        ∃ b o, mf.ops.val[i]? = some (.Load d b o)) →
        d ≠ p.ri.heap ∧ d ≠ p.ri.sp ∧
          (d.val ∈ MachEv.Arch.x86.csrs → d.val ∈ MachEv.savedCsrs MachEv.Arch.x86.csrs mf.saved_csr_mask.val) := by
  unfold mach_verify.segprod.fails_out at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv := add1_ok _ _ hi
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l', hl', h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, e⟩ := vidx_ok _ _ _ hmo
    rw [List.getElem?_eq_getElem hlt, ← e] at hq
    cases hq
    have el : l' = l := by
      unfold mach_verify.segprod.eq_target at hl'
      dsimp only at hl'
      obtain ⟨b1, hb1, hl'⟩ := (bind_eq_ok _ _ _).mp hl'
      cases b1 with
      | true => simpa using (Result.ok_injective hl').symm
      | false =>
        unfold mach.Cond.Insts.CoreCmpPartialEqCond.eq at hb1
        exact absurd (Result.ok_injective hb1) (by simp)
    subst el
    refine ⟨by obtain ⟨i1, hi1, hp⟩ := (bind_eq_ok _ _ _).mp h; rw [hl'] at hi1; cases Result.ok_injective hi1; exact hp,
      fun j h1 h2 d hd => ?_⟩
    rcases hd with ⟨s, ho⟩ | ⟨b, o, ho⟩
    · exact op_leaves_free (leaves_regs_all hb j (by omega) h2 _ ho) (.inl ⟨s, rfl⟩)
    · exact op_leaves_free (leaves_regs_all hb j (by omega) h2 _ ho) (.inr ⟨b, o, rfl⟩)

end Leaves

end BeamcProofs.RouteB.Checker.ArithCode
