import BeamcProofs.CertCheck.SegprodAbsorbStep
import BeamcProofs.RouteB.Checker.MacroFacts
import BeamcProofs.RouteB.Checker.MacroEmit
import BeamcProofs.RouteB.E2.ApplyMfaRun
import BeamcProofs.Sim.F0.FinishMach

/-!
# Inside a resolver's call (MACRO-FACTS 4; LV)

After an `ApplyMfa` resolver that returned, the run is at `CmpRI cret, 0`, then at the `Jcc Eq` it
does not take, then at the `CallInd` (in a tail call the window ends before the `FrameExit`, a
boundary): `resolver_ops` / `tail_ops` read the ops off the producer's checks, `window_state` follows
the run. None is a runtime call and the machine runs at each, so no run ends there (`windowEnds_of`).
-/

namespace BeamcProofs.RouteB.Checker.MacroWindow

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)

/-- An op read by the producer at `pos + k`. -/
theorem op_at {α} {v : alloc.vec.Vec α} {pos k i : Usize} {x : α} (hi : pos + k = ok i)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[pos.val + k.val]? = some x := by
  obtain ⟨lt, rfl⟩ := vidx_ok _ _ _ h
  have e : i.val = pos.val + k.val := by
    have := UScalar.add_equiv pos k
    rw [hi] at this; simp at this; exact this.2.1
  rw [← e]; exact List.getElem?_eq_getElem lt

set_option maxHeartbeats 2000000 in
/-- The three ops after a resolver the producer took for a call (`resolver_call_at`). -/
theorem resolver_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.resolver_call_at p mf pos = ok true) :
    ∃ l n, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.CallInd p.ri.cret n) := by
  unfold mach_verify.segprod.resolver_call_at at h
  obtain ⟨bt, hbt, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  cases bt with
  | true =>
    clear h
    unfold mach_verify.segprod.resolver_tramp_at at hbt
    obtain ⟨i6, hi6, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    dsimp only at hbt
    by_cases hge6 : i6 ≥ mf.ops.len
    · rw [if_pos hge6] at hbt; cases Result.ok_injective hbt
    rw [if_neg hge6] at hbt
    obtain ⟨r0, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo0, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨packed, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨i2, hi2, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo1, hmo1, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨cmp_ok, hcmp, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨i3, hi3, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo2, hmo2, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    cases mo2 <;> try (dsimp only at hbt; cases Result.ok_injective hbt)
    rename_i c label
    cases c <;> try (dsimp only at hbt; cases Result.ok_injective hbt)
    obtain ⟨i4, hi4, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo3, hmo3, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨call_ok, hcall, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨i5, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo4, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    cases mo4 <;> try (dsimp only at hbt; cases Result.ok_injective hbt)
    obtain ⟨i5b, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo5, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨chk_cmp_ok, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨mo6, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    obtain ⟨chk_jcc_ok, -, hbt⟩ := (bind_eq_ok _ _ _).mp hbt
    by_cases hp : packed = true
    swap; · rw [if_neg hp] at hbt; cases Result.ok_injective hbt
    rw [if_pos hp] at hbt
    by_cases hc : cmp_ok = true
    swap; · rw [if_neg hc] at hbt; cases Result.ok_injective hbt
    rw [if_pos hc] at hbt
    by_cases hcl : call_ok = true
    swap; · rw [if_neg hcl] at hbt; cases Result.ok_injective hbt
    rw [if_pos hcl] at hbt
    have e1 := op_at hi2 hmo1
    have e2 := op_at hi3 hmo2
    have e3 := op_at hi4 hmo3
    subst hc hcl
    have hmo1_eq : mo1 = .CmpRI p.ri.cret 0#i32 := by
      cases mo1 <;> first
        | (dsimp only at hcmp; cases Result.ok_injective hcmp)
        | (dsimp only at hcmp; split at hcmp
           · rename_i ha; have := Result.ok_injective hcmp; subst ha; simp at this; rw [this]
           · cases Result.ok_injective hcmp)
    have hmo3_eq : ∃ n, mo3 = .CallInd p.ri.cret n := by
      cases mo3 <;> first
        | (dsimp only at hcall; cases Result.ok_injective hcall)
        | (rename_i reg n; dsimp only at hcall; have := Result.ok_injective hcall; simp at this; exact ⟨n, by rw [this]⟩)
    obtain ⟨n, hmo3_eq⟩ := hmo3_eq
    rw [hmo1_eq] at e1
    rw [hmo3_eq] at e3
    exact ⟨label, n, e1, e2, e3⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hge : i ≥ mf.ops.len
  · rw [if_pos hge] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hge] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, cmp⟩, hcmp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨jcc, hjcc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨call, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc : cmp = true ∧ jcc = true ∧ call = true := by
    clear hcmp hjcc hcall hmo hmo1 hmo2 hi hi2 hi3
    revert h
    cases cmp <;> cases jcc <;> cases call <;> simp
  obtain ⟨rfl, rfl, rfl⟩ := hc
  have e1 := op_at hi2 hmo
  have e2 := op_at hi3 hmo1
  have e3 := op_at hi hmo2
  have c1 : mo = .CmpRI p.ri.cret 0#i32 ∧ p = p1 := by
    cases mo <;> first
      | (simp at hcmp; done)
      | (rename_i a imm
         by_cases ha : a = p.ri.cret
         · subst ha
           simp only [↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at hcmp
           exact ⟨by rw [hcmp.2], hcmp.1⟩
         · simp [ha] at hcmp)
  obtain ⟨c1, rfl⟩ := c1
  have c2 : ∃ l, mo1 = .Jcc .Eq l := by
    cases mo1 <;> first
      | (simp at hjcc; done)
      | (rename_i c l
         cases c <;> first
           | exact ⟨l, rfl⟩
           | (simp at hjcc; done))
  have c3 : ∃ n, mo2 = .CallInd p.ri.cret n := by
    cases mo2 <;> first
      | (simp at hcall; done)
      | (rename_i r n
         simp only [ok.injEq, decide_eq_true_eq] at hcall
         exact ⟨n, by rw [hcall]⟩)
  obtain ⟨l, rfl⟩ := c2
  obtain ⟨n, rfl⟩ := c3
  subst c1
  exact ⟨l, n, e1, e2, e3⟩

set_option maxHeartbeats 2000000 in
/-- The ops after a resolver of a tail call (`tail_mfa_at`). -/
theorem tail_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.tail_mfa_at p mf pos = ok true) :
    ∃ l n, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit n) ∧
      mf.ops.val[pos.val + 4]? = some (.TailJmpInd p.ri.cret) := by
  unfold mach_verify.segprod.tail_mfa_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  by_cases hge : i ≥ mf.ops.len
  · rw [if_pos hge] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hge] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨d, hd, h⟩ := (bind_eq_ok _ _ _).mp h
  have all : a = true ∧ b = true ∧ c = true ∧ d = true := by
    clear ha hb hc hd hmo hmo1 hmo2 hmo3 hi hi2 hi3 hi4
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := all
  have e1 := op_at hi2 hmo
  have e2 := op_at hi3 hmo1
  have e3 := op_at hi4 hmo2
  have e4 := op_at hi hmo3
  have c1 : mo = .CmpRI p.ri.cret 0#i32 := by
    cases mo <;> first
      | (simp at ha; done)
      | (rename_i r imm
         by_cases hr : r = p.ri.cret
         · subst hr
           simp only [↓reduceIte, ok.injEq, decide_eq_true_eq] at ha
           rw [ha]
         · simp [hr] at ha)
  have c2 : ∃ l, mo1 = .Jcc .Eq l := by
    cases mo1 <;> first
      | (simp at hb; done)
      | (rename_i c l
         cases c <;> first
           | exact ⟨l, rfl⟩
           | (simp at hb; done))
  have c3 : ∃ n, mo2 = .FrameExit n := by
    cases mo2 <;> first
      | (simp at hc; done)
      | exact ⟨_, rfl⟩
  have c4 : mo3 = .TailJmpInd p.ri.cret := by
    cases mo3 <;> first
      | (simp at hd; done)
      | (simp only [ok.injEq, decide_eq_true_eq] at hd; rw [hd])
  obtain ⟨l, rfl⟩ := c2
  obtain ⟨n, rfl⟩ := c3
  subst c1 c4
  exact ⟨l, n, e1, e2, e3, e4⟩

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFacts
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- What ties the producer's calls to the program (`cutCtxOf`'s identities): each function's ops
are the ones the producer read, `cret` is the return register, and the packed resolver resumes at
the next op. -/
structure ProducerOf (P : WProg World) : Prop where
  ops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val
  cret : ∀ g, (P.W g).p0.ri.cret.val = P.arch.retReg
  next : ∀ c, ResolverCallee c → (P.tbl.row c).resumes = .next
  lp : ∀ g ops, P.prog.funcs[g]? = some ops →
    BeamcProofs.CertCheck.SegprodTrace.LP (P.W g).mf (P.W g).p0.label_pos
  rets0 : ∀ g r0, (P.W g).p0.ri.rets.val[0]? = some r0 → r0.val = P.arch.retReg
  retNeHeap : P.arch.retReg ≠ P.arch.heapReg
  uniq : ∀ (g : Nat) ops, P.prog.funcs[g]? = some ops → BeamcProofs.Sim.F0.LabelsUnique ops
  below : ∀ g ops, P.prog.funcs[g]? = some ops →
    BeamcProofs.CertCheck.SegprodTrace.LabelsBelow (P.W g).mf

set_option maxHeartbeats 2000000 in
/-- The cold-trampoline ops of a packed resolver (`resolver_tramp_at`). -/
theorem tramp_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.resolver_tramp_at p mf pos = ok true) :
    ∃ (l_rerr l_chk : U32) (atPos : Usize) (r0 : U8),
      p.ri.rets.val[0]? = some r0 ∧
      mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
      mf.ops.val[pos.val + 4]? = some (.Label l_chk) ∧
      p.label_pos.val[l_rerr.val]? = some atPos ∧
      atPos ≠ mach_verify.segprod.NOPOS ∧
      mf.ops.val[atPos.val + 1]? = some (.MovRI r0 abi.TERM_THE_NON_VALUE) ∧
      mf.ops.val[atPos.val + 2]? = some (.Jmp l_chk) := by
  unfold mach_verify.segprod.resolver_tramp_at at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  by_cases hge6 : i6 ≥ mf.ops.len
  · rw [if_pos hge6] at h; cases Result.ok_injective h
  rw [if_neg hge6] at h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨packed, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cmp_ok, hcmp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases mo2 <;> try (dsimp only at h; cases Result.ok_injective h)
  rename_i c l_rerr
  cases c <;> try (dsimp only at h; cases Result.ok_injective h)
  obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨call_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
  cases mo4 <;> try (dsimp only at h; cases Result.ok_injective h)
  rename_i l_chk
  obtain ⟨i5b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨chk_cmp_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo6, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨chk_jcc_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hp : packed = true
  swap; · rw [if_neg hp] at h; cases Result.ok_injective h
  rw [if_pos hp] at h
  by_cases hc : cmp_ok = true
  swap; · rw [if_neg hc] at h; cases Result.ok_injective h
  rw [if_pos hc] at h
  by_cases hcl : call_ok = true
  swap; · rw [if_neg hcl] at h; cases Result.ok_injective h
  rw [if_pos hcl] at h
  by_cases hcc : chk_cmp_ok = true
  swap; · rw [if_neg hcc] at h; cases Result.ok_injective h
  rw [if_pos hcc] at h
  by_cases hcj : chk_jcc_ok = true
  swap; · rw [if_neg hcj] at h; cases Result.ok_injective h
  rw [if_pos hcj] at h
  obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h7 : (i7 != opt_verify.seg.NONE) = true
  · rw [if_pos h7] at h; cases Result.ok_injective h
  rw [if_neg h7] at h
  obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h8 : (i8 != opt_verify.seg.NONE) = true
  · rw [if_pos h8] at h; cases Result.ok_injective h
  rw [if_neg h8] at h
  obtain ⟨atPos, hatPos, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hno : atPos = mach_verify.segprod.NOPOS
  · rw [if_pos hno] at h; cases Result.ok_injective h
  rw [if_neg hno] at h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hge9 : i9 ≥ mf.ops.len
  · rw [if_pos hge9] at h; cases Result.ok_injective h
  rw [if_neg hge9] at h
  obtain ⟨i11, hi11, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo7, hmo7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mov_ok, hmov, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo8, hmo8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨jmp_ok, hjmp, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : mov_ok = true
  swap; · rw [if_neg hm] at h; cases Result.ok_injective h
  rw [if_pos hm] at h
  have hj : jmp_ok = true := Result.ok_injective h
  have e_r0 : p.ri.rets.val[0]? = some r0 := by
    obtain ⟨lt, rfl⟩ := vidx_ok _ _ _ hr0
    exact List.getElem?_eq_getElem lt
  have e1 := op_at hi2 hmo1
  have e2 := op_at hi3 hmo2
  have e4 := op_at hi5 hmo4
  have em := op_at hi11 hmo7
  have ej := op_at hi9 hmo8
  have hmo1_eq : mo1 = .CmpRI p.ri.cret 0#i32 := by
    rw [hc] at hcmp
    cases mo1 with
    | CmpRI a imm =>
      dsimp only at hcmp
      by_cases ha : a = p.ri.cret
      · subst ha
        rw [if_pos rfl] at hcmp
        rw [of_decide_eq_true (Result.ok_injective hcmp)]
      · rw [if_neg ha] at hcmp
        cases Result.ok_injective hcmp
    | _ => dsimp only at hcmp; cases Result.ok_injective hcmp
  have hmo7_eq : mo7 = .MovRI r0 abi.TERM_THE_NON_VALUE := by
    rw [hm] at hmov
    cases mo7 with
    | MovRI d imm =>
      dsimp only at hmov
      by_cases ha : d = r0
      · subst ha
        rw [if_pos rfl] at hmov
        rw [of_decide_eq_true (Result.ok_injective hmov)]
      · rw [if_neg ha] at hmov
        cases Result.ok_injective hmov
    | _ => dsimp only at hmov; cases Result.ok_injective hmov
  have hmo8_eq : mo8 = .Jmp l_chk := by
    rw [hj] at hjmp
    cases mo8 with
    | Jmp lbl =>
      dsimp only at hjmp
      rw [of_decide_eq_true (Result.ok_injective hjmp)]
    | _ => dsimp only at hjmp; cases Result.ok_injective hjmp
  have hlp : p.label_pos.val[l_rerr.val]? = some atPos := by
    unfold mach_verify.segprod.label_at at hatPos
    obtain ⟨il, hil, hatPos⟩ := (bind_eq_ok _ _ _).mp hatPos
    dsimp only at hatPos
    by_cases hlt : il < p.label_pos.len
    · rw [if_pos hlt] at hatPos
      obtain ⟨il2, hil2, hatPos⟩ := (bind_eq_ok _ _ _).mp hatPos
      obtain ⟨lt, rfl⟩ := vidx_ok _ _ _ hatPos
      have eil : il2.val = l_rerr.val := by
        have h := congrArg UScalar.val (Result.ok_injective hil2)
        rw [UScalar.cast_val_eq] at h
        have hlt32 : l_rerr.val < 2 ^ 32 := l_rerr.hmax
        have hbits : 32 ≤ System.Platform.numBits := by
          cases System.Platform.numBits_eq <;> omega
        have hltp : l_rerr.val < 2 ^ System.Platform.numBits :=
          lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by omega) hbits)
        change l_rerr.val % 2 ^ System.Platform.numBits = il2.val at h
        rw [Nat.mod_eq_of_lt hltp] at h
        exact h.symm
      rw [← eil]
      exact List.getElem?_eq_getElem lt
    · rw [if_neg hlt] at hatPos
      exact absurd (Result.ok_injective hatPos).symm hno
  rw [hmo1_eq] at e1
  rw [hmo7_eq] at em
  rw [hmo8_eq] at ej
  exact ⟨l_rerr, l_chk, atPos, r0, e_r0, e1, e2, e4, hlp, hno, em, ej⟩

/-- Taking a `Jcc .Eq` step when the condition holds. -/
theorem step_of_jccTaken {s s' : MachEv.State World} {tr : Trace} {ops : List beamc_core.mach.MachOp} {l : U32}
    (hf : P.prog.funcs[s.func]? = some ops) (ho : ops[s.m.pc]? = some (.Jcc .Eq l))
    (hc : s.m.condition .Eq = some true) (hstep : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    ∃ q, BeamcProofs.Sim.LabelAt ops l q ∧ s' = { s with m := s.m.goto q } := by
  have o' : P.prog.opAt s.func s.m.pc = some (.Jcc .Eq l) := by
    simp only [MachEv.Prog.opAt, hf, Option.bind_eq_bind]; exact ho
  cases hstep with
  | localOp _ hops' ms _ =>
    rw [hf] at hops'; cases hops'
    cases ms with
    | jccTaken h1' _ hl => rw [ho] at h1'; cases h1'; exact ⟨_, hl, rfl⟩
    | _ => simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, o'] at hc'
  | _ => simp_all

/-- Stepping over a `Label`. -/
theorem step_of_label {s s' : MachEv.State World} {tr : Trace} {ops : List beamc_core.mach.MachOp} {l : U32}
    (hf : P.prog.funcs[s.func]? = some ops) (ho : ops[s.m.pc]? = some (.Label l))
    (hstep : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    s' = { s with m := s.m.adv } := by
  have o' : P.prog.opAt s.func s.m.pc = some (.Label l) := by
    simp only [MachEv.Prog.opAt, hf, Option.bind_eq_bind]; exact ho
  cases hstep with
  | localOp _ hops' ms _ =>
    rw [hf] at hops'; cases hops'
    cases ms <;> simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, o'] at hc'
  | _ => simp_all

/-- Stepping over a `MovRI`. -/
theorem step_of_movRI {s s' : MachEv.State World} {tr : Trace} {ops : List beamc_core.mach.MachOp} {r : U8} {v : U64}
    (hf : P.prog.funcs[s.func]? = some ops) (ho : ops[s.m.pc]? = some (.MovRI r v))
    (hstep : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    s' = { s with m := (s.m.set r.val v.bv).adv } := by
  have o' : P.prog.opAt s.func s.m.pc = some (.MovRI r v) := by
    simp only [MachEv.Prog.opAt, hf, Option.bind_eq_bind]; exact ho
  cases hstep with
  | localOp _ hops' ms _ =>
    rw [hf] at hops'; cases hops'
    cases ms <;> simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, o'] at hc'
  | _ => simp_all

/-- **After a packed resolver with a cold trampoline that raised (`r0 = 0`)** the run steps through
`CmpRI`, `Jcc Eq l_rerr`, `Label l_rerr`, `MovRI r0, TNV`, `Jmp l_chk`. -/
theorem tramp_at (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat} (hin : InLen τ.len j)
    (htr : TrampRaised P τ.st i) (hij : i < j) (hj6 : j < i + 6) :
    (τ.st j).outcome = .running ∧ ∃ op, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some op ∧
      ((∃ a v, op = .CmpRI a v) ∨ (∃ c l, op = .Jcc c l) ∨ (∃ l, op = .Label l) ∨
        (∃ r v, op = .MovRI r v ∧ r.val ≠ P.arch.heapReg) ∨ (∃ l, op = .Jmp l)) := by
  obtain ⟨⟨⟨c, hcal, hcr⟩, q, hq, -⟩, ⟨qt, hqt, htr_ok⟩, hret0⟩ := htr
  have hqq : qt = q := UScalar.eq_of_val_eq (hqt.symm.trans hq)
  subst hqq
  have s0' := τ.step i (hin.le (by omega))
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal s0'
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, hrun, -⟩ := hrow
  rw [hP.next c hcr] at hres
  obtain ⟨hpc, hfn, -, -, -⟩ := hres
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hP.ops _ _ hops
  have at_ : ∀ k, P.prog.opAt (τ.st i).func k = ops[k]? := by
    intro k; simp [MachEv.Prog.opAt, hops]
  obtain ⟨l_rerr, l_chk, atPos, r0, hr0, h1, h2, -, hlp, hno, hm, hj⟩ := tramp_ops htr_ok
  have hr0_ne : r0.val ≠ P.arch.heapReg := by rw [hP.rets0 _ r0 hr0]; exact hP.retNeHeap
  have hlp' := hP.lp _ _ hops
  have o1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn, hpc, at_, hmf, hq]; exact h1
  rcases Nat.lt_or_ge j (i + 2) with hj1 | hj1
  · obtain rfl : j = i + 1 := by omega
    exact ⟨hrun, _, o1, .inl ⟨_, _, rfl⟩⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc]
  have r2 : (τ.st (i + 2)).outcome = .running := by rw [e2]; exact hrun
  have o2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hmf, hq]; exact h2
  rcases Nat.lt_or_ge j (i + 3) with hj2 | hj2
  · obtain rfl : j = i + 2 := by omega
    exact ⟨r2, _, o2, .inr (.inl ⟨_, _, rfl⟩)⟩
  have hcond : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret]
    simpa using hret0
  obtain ⟨l', hlab_mf, hlab_eq⟩ := (hP.lp _ _ hops).2 l_rerr.val atPos hlp hno
  obtain ⟨q3, hlab_q, e3⟩ := step_of_jccTaken (f2 ▸ hops) (by rw [p2, hmf, hq]; exact h2) hcond
    (τ.step (i + 2) (hin.le (by omega)))
  have hlab_at_mf : (P.W (τ.st i).func).mf.ops.val[atPos.val]? = some (.Label l_rerr) := by
    rcases hlab_eq with h | h
    · have : l' = l_rerr := UScalar.eq_of_val_eq h
      rwa [this] at hlab_mf
    · have hq_mf : (P.W (τ.st i).func).mf.ops.val[q3]? = some (.Label l_rerr) := by rwa [← hmf]
      have hbel : l_rerr.val < (P.W (τ.st i).func).mf.num_labels.val := (hP.below _ _ hops) q3 l_rerr hq_mf
      have hlen_lp := (hP.lp _ _ hops).1
      omega
  have hlab : ops[atPos.val]? = some (.Label l_rerr) := by rw [hmf]; exact hlab_at_mf
  have hq3_eq : q3 = atPos.val := hP.uniq _ _ hops l_rerr q3 atPos.val hlab_q hlab
  subst hq3_eq
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = atPos.val := by rw [e3]; rfl
  have r3 : (τ.st (i + 3)).outcome = .running := by rw [e3]; exact r2
  have o3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_]; exact hlab
  rcases Nat.lt_or_ge j (i + 4) with hj3 | hj3
  · obtain rfl : j = i + 3 := by omega
    exact ⟨r3, _, o3, .inr (.inr (.inl ⟨_, rfl⟩))⟩
  have e4 := step_of_label (f3 ▸ hops) (by rw [p3]; exact hlab) (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = atPos.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have r4 : (τ.st (i + 4)).outcome = .running := by rw [e4]; exact r3
  have o4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = some (.MovRI r0 abi.TERM_THE_NON_VALUE) := by
    rw [f4, p4, at_, hmf]; exact hm
  rcases Nat.lt_or_ge j (i + 5) with hj4 | hj4
  · obtain rfl : j = i + 4 := by omega
    exact ⟨r4, _, o4, .inr (.inr (.inr (.inl ⟨_, _, rfl, hr0_ne⟩)))⟩
  have e5 := step_of_movRI (f4 ▸ hops) (by rw [p4, hmf]; exact hm) (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = atPos.val + 2 := by rw [e5]; simp [MState.adv, MState.set, p4]
  have r5 : (τ.st (i + 5)).outcome = .running := by rw [e5]; exact r4
  have o5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_, hmf]; exact hj
  obtain rfl : j = i + 5 := by omega
  exact ⟨r5, _, o5, .inr (.inr (.inr (.inr ⟨_, rfl⟩)))⟩

/-- **After a resolver that returned** the run is at the ops after it, in the same function, one by one up to the third:
the `CmpRI`, the `Jcc Eq` it does not take, then the `CallInd`, or a tail call's `FrameExit`. -/
theorem resolver_at (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat} (hin : InLen τ.len j)
    (hr : Resolved P τ.st i) (hij : i < j) (hj4 : j < i + 4) :
    (τ.st j).outcome = .running ∧ (τ.st j).func = (τ.st i).func ∧ (τ.st j).m.pc = (τ.st i).m.pc + (j - i) ∧
      ∃ op, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some op ∧
        ((j = i + 1 ∧ ∃ a v, op = .CmpRI a v) ∨ (j = i + 2 ∧ ∃ l, op = .Jcc .Eq l) ∨
          (j = i + 3 ∧ ((∃ r n, op = .CallInd r n) ∨ ∃ n, op = .FrameExit n))) := by
  obtain ⟨⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩, hret⟩ := hr
  have s0' := τ.step i (hin.le (by omega))
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal s0'
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, hrun, -⟩ := hrow
  rw [hP.next c hcr] at hres
  obtain ⟨hpc, hfn, -, -, -⟩ := hres
  -- the function's ops
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨l, op3, h1, h2, h3, no3⟩ : ∃ l op3,
      ops[(τ.st i).m.pc + 1]? = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) ∧
      ops[(τ.st i).m.pc + 2]? = some (.Jcc .Eq l) ∧ ops[(τ.st i).m.pc + 3]? = some op3 ∧
      ((∃ r n, op3 = .CallInd r n) ∨ ∃ n, op3 = .FrameExit n) := by
    rw [hmf, hq]
    rcases hshape with h | h
    · obtain ⟨l, n, a, b, c⟩ := resolver_ops h
      exact ⟨l, _, a, b, c, .inl ⟨_, _, rfl⟩⟩
    · obtain ⟨l, n, a, b, c, -⟩ := tail_ops h
      exact ⟨l, _, a, b, c, .inr ⟨_, rfl⟩⟩
  have at_ : ∀ k, P.prog.opAt (τ.st i).func k = ops[k]? := by
    intro k; simp [MachEv.Prog.opAt, hops]
  -- the compare
  have o1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by rw [hfn, hpc, at_, h1]
  rcases Nat.lt_or_ge j (i + 2) with hj | hj
  · obtain rfl : j = i + 1 := by omega
    exact ⟨hrun, hfn, by rw [hpc]; omega, _, o1, .inl ⟨rfl, _, _, rfl⟩⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc]
  have r2 : (τ.st (i + 2)).outcome = .running := by rw [e2]; exact hrun
  have o2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l) := by
    rw [f2, p2, at_, h2]
  rcases Nat.lt_or_ge j (i + 3) with hj | hj
  · obtain rfl : j = i + 2 := by omega
    exact ⟨r2, f2, by rw [p2]; omega, _, o2, .inr (.inl ⟨rfl, _, rfl⟩)⟩
  have hcond : (τ.st (i + 2)).m.condition .Eq = some false := by
    rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret]
    simpa using hret
  obtain ⟨-, e3⟩ := BeamcProofs.RouteB.E2.step_jccNot o2 hcond (τ.step (i + 2) (hin.le (by omega)))
  obtain rfl : j = i + 3 := by omega
  have o3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some op3 := by
    rw [e3]
    simp only [MState.adv]
    rw [f2, p2, at_, h3]
  exact ⟨by rw [e3]; exact r2, by rw [e3]; exact f2, by rw [e3]; simp only [MState.adv]; rw [p2]; omega, _, o3,
    .inr (.inr ⟨rfl, no3⟩)⟩

/-- **A state inside a resolver's call** runs, at one of the ops after the resolver. -/
theorem window_op (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat}
    (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    (τ.st j).outcome = .running ∧ ∃ op, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some op ∧
      ((∃ a v, op = .CmpRI a v) ∨ (∃ c l, op = .Jcc c l) ∨ (∃ r n, op = .CallInd r n) ∨
        (∃ n, op = .FrameExit n) ∨ (∃ l, op = .Label l) ∨
        (∃ r v, op = .MovRI r v ∧ r.val ≠ P.arch.heapReg) ∨
        (∃ l, op = .Jmp l)) := by
  rcases hw with ⟨i, hij, hj4, hr, -⟩ | ⟨i, hij, hj6, htr⟩
  · obtain ⟨h1, -, -, op, ho, h⟩ := resolver_at hP hin hr hij hj4
    refine ⟨h1, op, ho, ?_⟩
    rcases h with ⟨-, h⟩ | ⟨-, l, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨_, l, h⟩)
    · exact .inr (.inr (h.imp id (fun h => .inl h)))
  · obtain ⟨h1, op, ho, h⟩ := tramp_at hP hin htr hij hj6
    refine ⟨h1, op, ho, ?_⟩
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

/-- **A state inside a resolver's call** runs, at an op that is no runtime call. -/
theorem window_state (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat}
    (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    (τ.st j).outcome = .running ∧ P.tbl.calleeAt P.prog (τ.st j).func (τ.st j).m.pc = none := by
  obtain ⟨hr, op, ho, h⟩ := window_op hP hin hw
  refine ⟨hr, ?_⟩
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;>
    simp [MachEv.AbiTable.calleeAt, ho]

/-- **MACRO-FACTS 4**: no run ends inside a resolver's call. -/
theorem windowEnds_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat} {output : Trace}
    {final : Final} (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final := by
  intro he
  obtain ⟨hr, hc⟩ := window_state hP hin hw
  obtain ⟨c, hc'⟩ := MacroEmit.ends_running hr he
  rw [hc] at hc'; cases hc'

/-- A position inside a stub after `i + 1` steps, with the stub entered before `i`, was inside at
`i` too. -/
theorem inStub_prev {st : Nat → MachEv.State World} {i : Nat} (h : InStub P st (i + 1)) :
    InStub P st i ∨ ∃ sb, AtStub P (st i) sb := by
  obtain ⟨i0, sb, hlt, hat, no⟩ := h
  rcases Nat.lt_or_ge i0 i with h' | h'
  · exact .inl ⟨i0, sb, h', hat, fun m h1 h2 => no m h1 (by omega)⟩
  · obtain rfl : i0 = i := by omega
    exact .inr ⟨sb, hat⟩

/-- **MACRO-FACTS 2**: a step that emits an external event ends at a boundary, or is a resolver's
that returned. `stubQuiet`: a cold stub's runtime call is a yield, an allocation or a stack growth
(`stub_at`, G7); `called`: any other runtime call the run comes to is a producer call (the walk's
position). -/
theorem emit_of {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : ProducerOf P)
    {τ : Traj (edgeW P mabi) s0}
    (stubQuiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (called : ∀ i c, InLen τ.len (i + 1) → ¬ InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → ¬ MacroEmit.QuietCallee c →
      Produced P (τ.st i))
    {i : Nat} (hin : InLen τ.len (i + 1))
    (ne : BeamcProofs.Opt.FullPassSound.eraseInternalEvents (τ.ev i) ≠ []) :
    B P τ.st (i + 1) ∨ Resolved P τ.st i ∨ TrampRaised P τ.st i := by
  have key : ∀ (s s' : MachEv.State World) (tr : Trace),
      MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s' →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ≠ [] →
      ∃ c, P.tbl.calleeAt P.prog s.func s.m.pc = some c ∧ ¬ MacroEmit.QuietCallee c := by
    rw [htbl]
    exact fun _ _ _ h hne => MacroEmit.emit_callee h hne
  obtain ⟨c, hc, loud⟩ := key _ _ _ (τ.step i hin) ne
  have hi : InLen τ.len i := hin.le (Nat.le_succ i)
  have out : ¬ InStub P τ.st i := fun h => loud (stubQuiet i c hi h hc)
  have out' : ¬ InStub P τ.st (i + 1) := by
    intro h
    rcases inStub_prev h with h | ⟨sb, cc, l, hop, -⟩
    · exact out h
    · simp only [opOf] at hop
      simp [MachEv.AbiTable.calleeAt, hop] at hc
  by_cases hw : InWindow P τ.st (i + 1)
  · rcases hw with ⟨i0, h1, h2, hr, h3⟩ | ⟨i0, h1, h2, htr⟩
    · rcases Nat.lt_or_ge i0 i with h | h
      · have := (window_state hP hi (.inl ⟨i0, h, by omega, hr, fun ht => by have := h3 ht; omega⟩)).2
        rw [hc] at this; cases this
      · obtain rfl : i0 = i := by omega
        exact .inr (.inl hr)
    · rcases Nat.lt_or_ge i0 i with h | h
      · have := (window_state hP hi (.inr ⟨i0, h, by omega, htr⟩)).2
        rw [hc] at this; cases this
      · obtain rfl : i0 = i := by omega
        exact .inr (.inr htr)
  · exact .inl (b_of_produced (called i c hin out hc loud) out' hw)

theorem runEvents_congr {ev ev' : Nat → Trace} : ∀ n, (∀ k, k < n → ev k = ev' k) →
    runEvents ev n = runEvents ev' n
  | 0, _ => by rw [runEvents_zero, runEvents_zero]
  | n + 1, h => by
    rw [runEvents_succ, runEvents_succ, runEvents_congr n fun k hk => h k (by omega),
      h n (Nat.lt_succ_self n)]

/-- A run cut at `j` and continued by one step. -/
theorem extend {T : Type} {edge : T → Trace → T → Prop} {a t : T} (τ : Traj edge a) {j : Nat}
    (hin : InLen τ.len j) {tr : Trace} (e : edge (τ.st j) tr t) :
    ∃ τ' : Traj edge a, τ'.len = some (j + 1) ∧ (∀ k, k ≤ j → τ'.st k = τ.st k) ∧
      (∀ k, k < j → τ'.ev k = τ.ev k) ∧ τ'.ev j = tr := by
  refine ⟨{ st := fun k => if k ≤ j then τ.st k else t
            ev := fun k => if k < j then τ.ev k else tr
            len := some (j + 1)
            start := by simp [τ.start]
            step := fun k hk => ?_ }, rfl, fun k hk => by simp [hk], fun k hk => by simp [hk],
    by simp⟩
  have hk' : k + 1 ≤ j + 1 := hk _ rfl
  rcases Nat.lt_or_ge k j with h | h
  · simp only [show k ≤ j by omega, show k + 1 ≤ j by omega, h, if_true]
    exact τ.step k (hin.le (by omega))
  · obtain rfl : k = j := by omega
    simpa using e

/-- A step at no runtime call emits nothing. -/
theorem silent_off {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (off : P.tbl.calleeAt P.prog s.func s.m.pc = none) : tr = [] := by
  cases h with
  | rtCall _ hc => rw [off] at hc; cases hc
  | _ => rfl

/-- **MACRO-FACTS 5** (`Settles`): from inside a resolver's call some run reaches its end, silently.
`can`: a running state at no runtime call steps (the guard's `CanStep`, CUT-P-GUARD). -/
theorem settles_of {σ0 : State World} (hP : ProducerOf P)
    {F : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ} (hF : ∀ τ, FollowedAt (F τ))
    (can : ∀ (τ : Traj (edgeW P mabi) s0) j, InLen τ.len j →
      MachEv.CanStep P.arch mabi P.prog P.tbl (τ.st j)) : Settles F := by
  have go : ∀ d (τ : Traj (edgeW P mabi) s0) (i j : Nat), i < j → j + d = i + 4 →
      InLen τ.len j → Resolved P τ.st i →
      ∃ (τ' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ'.len k' ∧ AfterWindow P τ'.st k' ∧
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ'.ev k') =
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ.ev j) := by
    intro d
    induction d with
    | zero =>
      intro τ i j _ hj hin hr
      obtain rfl : j = i + 4 := by omega
      exact ⟨τ, i + 4, hin, .inl ⟨i, hr, .inl rfl⟩, rfl⟩
    | succ d ih =>
      intro τ i j hij hj hin hr
      by_cases ht : j = i + 3 ∧ AtTailResolver P (τ.st i)
      · exact ⟨τ, j, hin, .inl ⟨i, hr, .inr ht⟩, rfl⟩
      obtain ⟨run, off⟩ := window_state hP hin (.inl ⟨i, hij, by omega, hr, fun h => by
        by_contra hge
        exact ht ⟨by omega, h⟩⟩)
      obtain ⟨tr, t, e⟩ := can τ j hin run off P.runtime
      have quiet := silent_off e off
      subst quiet
      obtain ⟨τ1, hlen, hst, hev, hj1⟩ := extend τ hin e
      have hr1 : Resolved P τ1.st i := by
        refine ⟨?_, ?_⟩
        · rw [hst i (by omega)]; exact hr.1
        · rw [hst (i + 1) (by omega)]; exact hr.2
      obtain ⟨τ2, k', h1, h2, h3⟩ := ih τ1 i (j + 1) (by omega) (by omega)
        (by rw [hlen]; intro n hn; cases hn; exact Nat.le_refl _) hr1
      refine ⟨τ2, k', h1, h2, h3.trans ?_⟩
      rw [runEvents_succ, hj1, List.append_nil, runEvents_congr j hev]
  have goTramp : ∀ d (τ : Traj (edgeW P mabi) s0) (i j : Nat), i < j → j + d = i + 6 →
      InLen τ.len j → TrampRaised P τ.st i →
      ∃ (τ' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ'.len k' ∧ AfterWindow P τ'.st k' ∧
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ'.ev k') =
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ.ev j) := by
    intro d
    induction d with
    | zero =>
      intro τ i j _ hj hin htr
      obtain rfl : j = i + 6 := by omega
      exact ⟨τ, i + 6, hin, .inr ⟨i, htr, rfl⟩, rfl⟩
    | succ d ih =>
      intro τ i j hij hj hin htr
      obtain ⟨run, off⟩ := window_state hP hin (.inr ⟨i, hij, by omega, htr⟩)
      obtain ⟨tr, t, e⟩ := can τ j hin run off P.runtime
      have quiet := silent_off e off
      subst quiet
      obtain ⟨τ1, hlen, hst, hev, hj1⟩ := extend τ hin e
      have htr1 : TrampRaised P τ1.st i := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hst i (by omega)]; exact htr.1
        · rw [hst i (by omega)]; exact htr.2.1
        · rw [hst (i + 1) (by omega)]; exact htr.2.2
      obtain ⟨τ2, k', h1, h2, h3⟩ := ih τ1 i (j + 1) (by omega) (by omega)
        (by rw [hlen]; intro n hn; cases hn; exact Nat.le_refl _) htr1
      refine ⟨τ2, k', h1, h2, h3.trans ?_⟩
      rw [runEvents_succ, hj1, List.append_nil, runEvents_congr j hev]
  intro τ j hin hw
  rcases hw with ⟨i, hij, hj4, hr, -⟩ | ⟨i, hij, hj6, htr⟩
  · obtain ⟨τ', k', h1, h2, h3⟩ := go (i + 4 - j) τ i j hij (by omega) hin hr
    exact ⟨τ', k', h1, by rw [(hF τ').bounds]; exact .inr (.inr (.inl h2)), h3⟩
  · obtain ⟨τ', k', h1, h2, h3⟩ := goTramp (i + 6 - j) τ i j hij (by omega) hin htr
    exact ⟨τ', k', h1, by rw [(hF τ').bounds]; exact .inr (.inr (.inl h2)), h3⟩

/-- **What a walk boundary comes to**: over the ops the producer absorbs, the run comes to
a producer call, to the end of its activation, to an unwinding jump, or goes on in propagation
code. -/
def ComesTo (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop :=
  ∃ i, k ≤ i ∧ (Produced P (st i) ∨ AtEnd P (st i) ∨ UnwindJump P (st i) ∨ InProp P st (i + 1))

/-- **From a boundary to a later one**: past the call it comes to, or where that call's stub comes
back (`back`), or where a resolver's call is done. -/
theorem next_boundary {st : Nat → MachEv.State World}
    (back : ∀ i sb, AtStub P (st i) sb → ∃ j, i < j ∧ AtBack P (st j) sb)
    {k : Nat} (h : ComesTo P st k) : ∃ k', k < k' ∧ B P st k' := by
  obtain ⟨i, hk, hp | he | hu | hi⟩ := h
  · by_cases hs : InStub P st (i + 1)
    · obtain ⟨i0, sb, hlt, hat, no⟩ := hs
      classical
      have ex : ∃ j, i0 < j ∧ AtBack P (st j) sb := back i0 sb hat
      have hj := Nat.find_spec ex
      have hmin : ∀ m, m < Nat.find ex → ¬ (i0 < m ∧ AtBack P (st m) sb) :=
        fun m hm => Nat.find_min ex hm
      have hgt : i + 1 < Nat.find ex := by
        by_contra hle
        exact no _ hj.1 (by omega) hj.2
      exact ⟨Nat.find ex, by omega, .inr (.inl ⟨i0, sb, hj.1, hat, hj.2,
        fun m h1 h2 h3 => hmin m h2 ⟨h1, h3⟩⟩)⟩
    · by_cases hw : InWindow P st (i + 1)
      · rcases hw with ⟨i0, h1, h2, hr, -⟩ | ⟨i0, h1, h2, htr⟩
        · exact ⟨i0 + 4, by omega, .inr (.inr (.inl (.inl ⟨i0, hr, .inl rfl⟩)))⟩
        · exact ⟨i0 + 6, by omega, .inr (.inr (.inl (.inr ⟨i0, htr, rfl⟩)))⟩
      · exact ⟨i + 1, by omega, b_of_produced hp hs hw⟩
  · exact ⟨i + 1, by omega, b_of_end he⟩
  · by_cases htr : ∃ r, i = r + 2 ∧ TrampRaised P st r
    · obtain ⟨r, rfl, htr⟩ := htr
      exact ⟨r + 6, by omega, .inr (.inr (.inl (.inr ⟨r, htr, rfl⟩)))⟩
    · exact ⟨i + 1, by omega, b_of_unwind hu htr⟩
  · exact ⟨i + 1, by omega, .inr (.inr (.inr (.inl hi)))⟩

/-- The last boundary at or before a position. -/
theorem last_boundary {st : Nat → MachEv.State World} (h0 : B P st 0) :
    ∀ j, ∃ k, k ≤ j ∧ B P st k ∧ ∀ m, k < m → m ≤ j → ¬ B P st m := by
  intro j
  induction j with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun m h1 h2 => by omega⟩
  | succ j ih =>
    by_cases h : B P st (j + 1)
    · exact ⟨j + 1, Nat.le_refl _, h, fun m h1 h2 => by omega⟩
    · obtain ⟨k, hk, hb, no⟩ := ih
      refine ⟨k, by omega, hb, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge j m with h' | h'
      · obtain rfl : m = j + 1 := by omega
        exact h
      · exact no m h1 h'

/-- **MACRO-FACTS 1**: a run has a boundary after every position, given one after every boundary. -/
theorem later_all {st : Nat → MachEv.State World} (h0 : B P st 0)
    (next : ∀ k, B P st k → ∃ k', k < k' ∧ B P st k') : ∀ j, ∃ k', j < k' ∧ B P st k' := by
  intro j
  obtain ⟨k, -, hb, no⟩ := last_boundary h0 j
  obtain ⟨k', h1, h2⟩ := next k hb
  exact ⟨k', by
    by_contra hc
    exact no k' h1 (by omega) h2, h2⟩

end BeamcProofs.RouteB.Checker.MacroWindow
