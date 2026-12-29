import BeamcProofs.CertCheck.DenoteEval
import BeamcProofs.Sim.MachToIsa

/-!
# `StepEffect` of the data `MachOp`s (L1 / E2 interface, LV 12-14)

The semantic half of the Mach-side `SymStep` soundness for the straight-line data ops (P1 / L1 /
LV split, 12-14 01:28): **given the writes a segment step carries and one `MachStep` of the op,
the step's `StepEffect` holds.** Which writes the producer (`mach_verify::segprod`) emits for an
op is E2's other half (on the extracted producer); here the written nodes enter only through
what they denote (`DenoteW`, before the step) and `MachTree` (so `denote_eval` turns the relation
into `evalW`).

* generic constructors: `StepEffect.reg` (one register), `.regFlags` (a register and the flags),
  `.flags` (the flags), `.store` (one 8-byte store), `.none` (no write);
* per op: the machine post-state of `MachStep` at that op (`*_post`), and the `StepEffect` of the
  producer's writes (`*_effect`).
-/

namespace BeamcProofs.RouteB.Checker.MachStepEffect

open Aeneas.Std
open BeamcProofs.Sim
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.DenoteEval

abbrev Loc := BeamcCore.CertCheck.opt_verify.seg.Loc
open BeamcCore.CertCheck.opt_verify.seg (Loc.Reg Loc.Flags Loc.Mem)
abbrev Wr := BeamcCore.CertCheck.opt_verify.seg.Write

/-! ## Generic constructors -/

/-- A node written by the step: not `NONE`, a machine tree, denoting `v` before the step. -/
structure Writes (A : WArena) (E : WEnv) (R : Reads) (x : U32) (v : BitVec 64) : Prop where
  ne : x.val ≠ noneIdx
  tree : MachTree A x.val
  den : DenoteW A E R x.val v

theorem Writes.eval {A : WArena} {E : WEnv} {R : Reads} {x : U32} {v : BitVec 64}
    (h : Writes A E R x v) {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) :
    evalW A E ρ R (x.val + 1) x.val = v :=
  (denote_eval pv h.den h.tree).symm

theorem lastWrite_one {l l' : Loc} {x : U32} {i : Nat}
    (h : LastWrite [⟨l, x⟩] l' i) : l = l' ∧ i = x.val := by
  obtain ⟨k, hk, hl, hv, -, -⟩ := h
  simp only [List.length_cons, List.length_nil] at hk
  obtain rfl : k = 0 := by omega
  exact ⟨hl, hv.symm⟩

theorem lastWrite_two {l₁ l₂ l : Loc} {x₁ x₂ : U32} {i : Nat}
    (h : LastWrite [⟨l₁, x₁⟩, ⟨l₂, x₂⟩] l i) :
    (l₁ = l ∧ i = x₁.val ∧ l₂ ≠ l) ∨ (l₂ = l ∧ i = x₂.val) := by
  obtain ⟨k, hk, hl, hv, -, later⟩ := h
  simp only [List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ => exact .inl ⟨hl, hv.symm, later 1 (by simp) (by omega)⟩
  | 1, _ => exact .inr ⟨hl, hv.symm⟩

theorem U32.val_ne {a b : U32} (h : a ≠ b) : a.val ≠ b.val := by
  intro e; apply h; cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq e

theorem regK_one {r r' x : U32} (h : NoWrite [⟨.Reg r, x⟩] (.Reg r')) : r'.val ≠ r.val := by
  have hne := h _ (List.mem_singleton_self _)
  simp only [ne_eq, BeamcCore.CertCheck.opt_verify.seg.Loc.Reg.injEq] at hne
  exact U32.val_ne (Ne.symm hne)

theorem regK_two {r r' x : U32} {w : Wr} (h : NoWrite [⟨.Reg r, x⟩, w] (.Reg r')) :
    r'.val ≠ r.val := by
  have hne := h _ (List.mem_cons_self ..)
  simp only [ne_eq, BeamcCore.CertCheck.opt_verify.seg.Loc.Reg.injEq] at hne
  exact U32.val_ne (Ne.symm hne)

/-- A step that writes nothing. -/
theorem StepEffect.none {A : WArena} {E : WEnv} {R R' : Reads}
    (hreg : R'.reg = R.reg) (hfl : R'.flagState = R.flagState) (hmem : R'.mem = R.mem) :
    StepEffect A E R R' [] where
  regW _ _ h := by obtain ⟨k, hk, -⟩ := h; simp at hk
  regK _ _ := by rw [hreg]
  flagsW _ h := by obtain ⟨k, hk, -⟩ := h; simp at hk
  flagsK _ := hfl
  mem _ _ := ⟨[], by simp [memW], by simp [memW], by simp [memW, hmem]⟩

/-- One register write `r := x` (`x` denoting `v`), everything else unchanged. -/
theorem StepEffect.reg {A : WArena} {E : WEnv} {R R' : Reads} {r x : U32} {v : BitVec 64}
    (hx : Writes A E R x v) (hreg : R'.reg = Function.update R.reg r.val v)
    (hfl : R'.flagState = R.flagState) (hmem : R'.mem = R.mem) :
    StepEffect A E R R' [⟨.Reg r, x⟩] where
  regW r' i h ρ pv := by
    obtain ⟨hl, rfl⟩ := lastWrite_one h
    cases hl
    rw [hreg, Function.update_self, hx.eval pv]
  regK r' h := by
    rw [hreg, Function.update_of_ne (regK_one h)]
  flagsW i h := by obtain ⟨hl, -⟩ := lastWrite_one h; cases hl
  flagsK _ := hfl
  mem _ _ := ⟨[], by simp [memW], by simp [memW], by simp [memW, hmem]⟩

/-- A register write `r := x` and a flags write `f` (`NONE`: clobbered). -/
theorem StepEffect.regFlags {A : WArena} {E : WEnv} {R R' : Reads} {r x f : U32} {v : BitVec 64}
    (hx : Writes A E R x v) (hreg : R'.reg = Function.update R.reg r.val v)
    (hf : f.val ≠ noneIdx → FlagsW A E R f.val R') (hmem : R'.mem = R.mem) :
    StepEffect A E R R' [⟨.Reg r, x⟩, ⟨.Flags, f⟩] where
  regW r' i h ρ pv := by
    rcases lastWrite_two h with ⟨hl, rfl, -⟩ | ⟨hl, -⟩
    · cases hl; rw [hreg, Function.update_self, hx.eval pv]
    · cases hl
  regK r' h := by
    rw [hreg, Function.update_of_ne (regK_two h)]
  flagsW i h := by
    rcases lastWrite_two h with ⟨hl, -, -⟩ | ⟨-, rfl⟩
    · cases hl
    · obtain ⟨k, hk, hl, hv, hn, -⟩ := h
      exact hf (by
        match k, hk with
        | 0, _ => cases hl
        | 1, _ => simpa using hv ▸ hn)
  flagsK h := absurd rfl (h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  mem _ _ := ⟨[], by simp [memW], by simp [memW], by simp [memW, hmem]⟩

/-- A flags write `f` only. -/
theorem StepEffect.flags {A : WArena} {E : WEnv} {R R' : Reads} {f : U32}
    (hreg : R'.reg = R.reg) (hf : f.val ≠ noneIdx → FlagsW A E R f.val R')
    (hmem : R'.mem = R.mem) :
    StepEffect A E R R' [⟨.Flags, f⟩] where
  regW r' i h := by obtain ⟨hl, -⟩ := lastWrite_one h; cases hl
  regK _ _ := by rw [hreg]
  flagsW i h := by
    obtain ⟨-, rfl⟩ := lastWrite_one h
    obtain ⟨k, hk, -, -, hn, -⟩ := h
    exact hf (by simp only [List.length_cons, List.length_nil] at hk
                 obtain rfl : k = 0 := by omega
                 simpa using hn)
  flagsK h := absurd rfl (h _ (List.mem_singleton_self _))
  mem _ _ := ⟨[], by simp [memW], by simp [memW], by simp [memW, hmem]⟩

/-- One 8-byte store `[a] := x`. -/
theorem StepEffect.store {A : WArena} {E : WEnv} {R R' : Reads} {a x : U32} {wa v : BitVec 64}
    (ha : Writes A E R a wa) (hx : Writes A E R x v) (hreg : R'.reg = R.reg)
    (hfl : R'.flagState = R.flagState) (hmem : R'.mem = R.mem.write64 wa v) :
    StepEffect A E R R' [⟨.Mem a 8#u8, x⟩] where
  regW r' i h := by obtain ⟨hl, -⟩ := lastWrite_one h; cases hl
  regK _ _ := by rw [hreg]
  flagsW i h := by obtain ⟨hl, -⟩ := lastWrite_one h; cases hl
  flagsK _ := hfl
  mem ρ pv := by
    refine ⟨[v], by simp [memW], ?_, ?_⟩
    · intro k hk hv _
      simp only [memW, List.filterMap_cons, List.filterMap_nil, List.length_cons,
        List.length_nil] at hk
      obtain rfl : k = 0 := by omega
      simp only [memW, List.filterMap_cons, List.filterMap_nil, List.getElem_cons_zero]
      exact (hx.eval pv).symm
    · simp only [memW, List.filterMap_cons, List.filterMap_nil, List.zip_cons_cons,
        List.zip_nil_left, List.foldl_cons, List.foldl_nil]
      rw [hmem, ha.eval pv]

/-! ## Building `Writes` from the producer's node shapes (E2) -/

section
variable {A : WArena} {E : WEnv} {R : Reads}

theorem Writes.inReg {x r : U32} (hx : x.val ≠ noneIdx) (hn : A[x.val]? = some (WNode.InReg r)) :
    Writes A E R x (R.reg r.val) :=
  ⟨hx, .mk hn rfl (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW]),
    .inReg hn⟩

theorem Writes.imm {x : U32} {c : U64} (hx : x.val ≠ noneIdx) (hn : A[x.val]? = some (WNode.Imm c)) :
    Writes A E R x (BitVec.ofNat 64 c.val) :=
  ⟨hx, .mk hn rfl (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW]), .imm hn⟩

theorem Writes.spEntry {x : U32} (hx : x.val ≠ noneIdx) (hn : A[x.val]? = some WNode.SpEntry) :
    Writes A E R x E.spEntry :=
  ⟨hx, .mk hn rfl (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW]),
    .spEntry hn⟩

theorem Writes.ctx {x : U32} (hx : x.val ≠ noneIdx) (hn : A[x.val]? = some WNode.Ctx) :
    Writes A E R x E.ctx :=
  ⟨hx, .mk hn rfl (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW]), .ctx hn⟩

/-- A child read leaf is never the flags leaf (`Writes` excludes it: no word denotes `InFlags`). -/
theorem Writes.not_flags {x : U32} {v : BitVec 64} (h : Writes A E R x v) :
    isFlagsLeaf A[x.val]? = false := by
  cases hx : A[x.val]? with
  | none => rfl
  | some w =>
    cases w <;> simp [isFlagsLeaf]
    exact not_denote_flags hx h.den

theorem Writes.add {x a b : U32} {wa wb : BitVec 64} (hx : x.val ≠ noneIdx)
    (hn : A[x.val]? = some (WNode.Add a b)) (lt : a.val < x.val ∧ b.val < x.val)
    (ha : Writes A E R a wa) (hb : Writes A E R b wb) : Writes A E R x (wa + wb) := by
  refine ⟨hx, .mk hn rfl ?_ ?_ ?_, .add hn lt ha.den hb.den⟩
  · simp only [flagsPlaced, kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨ha.not_flags, hb.not_flags⟩
  · simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact lt
  · simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha.tree, hb.tree⟩

theorem Writes.sub {x a b : U32} {wa wb : BitVec 64} (hx : x.val ≠ noneIdx)
    (hn : A[x.val]? = some (WNode.Sub a b)) (lt : a.val < x.val ∧ b.val < x.val)
    (ha : Writes A E R a wa) (hb : Writes A E R b wb) : Writes A E R x (wa - wb) := by
  refine ⟨hx, .mk hn rfl ?_ ?_ ?_, .sub hn lt ha.den hb.den⟩
  · simp only [flagsPlaced, kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨ha.not_flags, hb.not_flags⟩
  · simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact lt
  · simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha.tree, hb.tree⟩

/-- `in_mem(a, w)` (`w` one of the widths `#1511` admits): the `w`-byte read at `a`'s word. -/
theorem Writes.inMem {x a : U32} {w : U8} {wa : BitVec 64} (hx : x.val ≠ noneIdx)
    (hn : A[x.val]? = some (WNode.InMem a w)) (lt : a.val < x.val)
    (hw : w.val = 1 ∨ w.val = 2 ∨ w.val = 4 ∨ w.val = 8) (ha : Writes A E R a wa) :
    Writes A E R x (R.mem.readSized wa w.val) := by
  refine ⟨hx, .mk hn (by simpa [allowedW] using hw) ?_ ?_ ?_, .inMem hn lt ha.den⟩
  · simp only [flagsPlaced, kidsW, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ha.not_flags
  · simpa [kidsW] using lt
  · simpa [kidsW] using ha.tree

end

/-! ## The reads of a machine post-state -/

@[simp] theorem ofState_reg (m : MState) : (Reads.ofState m).reg = m.regs := rfl
@[simp] theorem ofState_mem (m : MState) : (Reads.ofState m).mem = m.mem := rfl
theorem ofState_flagState_of_no_mul (m : MState) (hm : m.mulOverflow = none) :
    (Reads.ofState m).flagState = (m.flags, m.xflags) := by
  simp [Reads.flagState, Reads.ofState, hm]

/-! ## Inversion of `MachStep` at a data op -/

section
variable {ops : List beamc_core.mach.MachOp} {m m' : MState}

theorem movRR_post {d s} (hop : ops[m.pc]? = some (.MovRR d s)) (st : MachStep ops m m') :
    m' = (m.set d.val (m.regs s.val)).adv := by
  cases st <;> simp_all

theorem movRI_post {d imm} (hop : ops[m.pc]? = some (.MovRI d imm)) (st : MachStep ops m m') :
    m' = (m.set d.val imm.bv).adv := by
  cases st <;> simp_all

theorem load_post {d b off} (hop : ops[m.pc]? = some (.Load d b off)) (st : MachStep ops m m') :
    m' = (m.load64 d.val b.val off).adv := by
  cases st <;> simp_all

theorem store_post {r b off} (hop : ops[m.pc]? = some (.Store r b off)) (st : MachStep ops m m') :
    m' = (m.store64 r.val b.val off).adv := by
  cases st <;> simp_all

theorem lea_post {d b off} (hop : ops[m.pc]? = some (.Lea d b off)) (st : MachStep ops m m') :
    m' = (m.set d.val (m.addr b.val off)).adv := by
  cases st <;> simp_all

theorem aluRR_post {op d s} (hop : ops[m.pc]? = some (.AluRR op d s)) (st : MachStep ops m m') :
    m' = (m.alu op d.val (m.regs d.val) (m.regs s.val)).adv := by
  cases st <;> simp_all

theorem aluRI_post {op d imm} (hop : ops[m.pc]? = some (.AluRI op d imm))
    (st : MachStep ops m m') :
    m' = (m.alu op d.val (m.regs d.val) (imm.bv.signExtend 64)).adv := by
  cases st <;> simp_all

theorem mulOvf_post {d r} (hop : ops[m.pc]? = some (.MulOvf d r)) (st : MachStep ops m m') :
    m' = (m.mulOvf d.val r.val).adv := by
  cases st <;> simp_all

theorem shift_post {op d amt} (hop : ops[m.pc]? = some (.Shift op d amt))
    (st : MachStep ops m m') : m' = (m.shift op d.val d.val amt).adv := by
  cases st <;> simp_all

theorem cmpRR_post {a b} (hop : ops[m.pc]? = some (.CmpRR a b)) (st : MachStep ops m m') :
    m' = (m.setFlags (some (m.regs a.val, m.regs b.val))).adv := by
  cases st <;> simp_all

theorem cmpRI_post {a imm} (hop : ops[m.pc]? = some (.CmpRI a imm)) (st : MachStep ops m m') :
    m' = (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv := by
  cases st <;> simp_all

theorem setCC_post {c d} (hop : ops[m.pc]? = some (.SetCC c d)) (st : MachStep ops m m') :
    ∃ r, m.condition c = some r ∧ m' = (m.set d.val (boolWord r)).adv := by
  cases st <;> simp_all

theorem leaSym_post {d sym} (hop : ops[m.pc]? = some (.LeaSym d sym)) (st : MachStep ops m m') :
    m' = (m.set d.val (m.env.syms sym)).adv := by
  cases st <;> simp_all

theorem primDesc_post {d l} (hop : ops[m.pc]? = some (.PrimDesc d l)) (st : MachStep ops m m') :
    m' = (m.set d.val (m.env.prims l)).adv := by
  cases st <;> simp_all

theorem floatCmp_post {a b} (hop : ops[m.pc]? = some (.FloatCmp a b)) (st : MachStep ops m m') :
    m' = (m.fcmp a.val b.val).adv := by
  cases st <;> simp_all

theorem label_post {l} (hop : ops[m.pc]? = some (.Label l)) (st : MachStep ops m m') :
    m' = m.adv := by
  cases st <;> simp_all


theorem loadIdx_post {d b i size} (hop : ops[m.pc]? = some (.LoadIdx d b i size))
    (st : MachStep ops m m') :
    m' = (m.set d.val (m.mem.readSized (m.regs b.val + m.regs i.val) size.val)).adv := by
  cases st <;> simp_all

theorem jmp_post {l} (hop : ops[m.pc]? = some (.Jmp l)) (st : MachStep ops m m') :
    ∃ k, LabelAt ops l k ∧ m' = m.goto k := by
  cases st <;> simp_all <;> exact ⟨_, ‹_›, rfl⟩

theorem jcc_post {c l} (hop : ops[m.pc]? = some (.Jcc c l)) (st : MachStep ops m m') :
    (m.condition c = some true ∧ ∃ k, LabelAt ops l k ∧ m' = m.goto k) ∨
      (m.condition c = some false ∧ m' = m.adv) := by
  cases st <;> simp_all <;> exact ⟨_, ‹_›, rfl⟩

end

/-! ## Per op: the `StepEffect` of the producer's writes

`R = Reads.ofState m`. The written nodes enter through `Writes` (what they denote before the
step); E2 discharges those from the producer's node shapes (`in_reg`, `SpEntry + d` under the
`pins`, `Imm`, ...). -/

section
variable {ops : List beamc_core.mach.MachOp} {m m' : MState} {A : WArena} {E : WEnv}

theorem update_congr {f : Nat → BitVec 64} {a b : Nat} (h : a = b) (v : BitVec 64) :
    Function.update f a v = Function.update f b v := by rw [h]

/-- `MovRR d s`: `[Reg d := x]`, `x` denoting `s`'s word. -/
theorem movRR_effect {d s} (hop : ops[m.pc]? = some (.MovRR d s)) (st : MachStep ops m m')
    {r x : U32} (hr : r.val = d.val) (hx : Writes A E (Reads.ofState m) x (m.regs s.val)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := movRR_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- `MovRI d imm`: `[Reg d := x]`, `x` denoting the immediate. -/
theorem movRI_effect {d imm} (hop : ops[m.pc]? = some (.MovRI d imm)) (st : MachStep ops m m')
    {r x : U32} (hr : r.val = d.val) (hx : Writes A E (Reads.ofState m) x imm.bv) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := movRI_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- `Load d b off`: `[Reg d := x]`, `x` denoting the word at `b + off` (`in_mem(addr, 8)`). -/
theorem load_effect {d b off} (hop : ops[m.pc]? = some (.Load d b off)) (st : MachStep ops m m')
    {r x : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (m.mem.read64 (m.addr b.val off))) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := load_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.load64, MState.set, hr]) rfl rfl, rfl⟩

/-- `Store s b off`: `[Mem(a, 8) := x]`, `a` denoting `b + off`, `x` denoting `s`'s word. -/
theorem store_effect {s b off} (hop : ops[m.pc]? = some (.Store s b off))
    (st : MachStep ops m m') {a x : U32}
    (ha : Writes A E (Reads.ofState m) a (m.addr b.val off))
    (hx : Writes A E (Reads.ofState m) x (m.regs s.val)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Mem a 8#u8, x⟩] ∧
      m'.pc = m.pc + 1 := by
  obtain rfl := store_post hop st
  exact ⟨StepEffect.store ha hx rfl rfl rfl, rfl⟩

/-- `Lea d b off`: `[Reg d := x]`, `x` denoting `b + off`. -/
theorem lea_effect {d b off} (hop : ops[m.pc]? = some (.Lea d b off)) (st : MachStep ops m m')
    {r x : U32} (hr : r.val = d.val) (hx : Writes A E (Reads.ofState m) x (m.addr b.val off)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := lea_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- **The flags an ALU op leaves, as the producer writes them** (`flags_of`): `Add(a, b)`,
`Sub(a, b)`, `Sub(res, Imm 0)` for the logical ops (on a target that sets them,
`env.logicFlags`), `NONE` for `Mul`. -/
def AluFlagsNode (A : WArena) (E : WEnv) (R : Reads) (op : beamc_core.mach.AluOp)
    (wa wb : BitVec 64) (f : U32) : Prop :=
  match op with
  | .Add => ∃ a b, A[f.val]? = some (.Add a b) ∧ DenoteW A E R (u a) wa ∧ DenoteW A E R (u b) wb
  | .Sub => ∃ a b, A[f.val]? = some (.Sub a b) ∧ DenoteW A E R (u a) wa ∧ DenoteW A E R (u b) wb
  | .And | .Or | .Xor => ∃ x z c, A[f.val]? = some (.Sub x z) ∧
      DenoteW A E R (u x) (aluVal op wa wb) ∧ A[u z]? = some (.Imm c) ∧ c.val = 0
  | .Mul => f.val = noneIdx

theorem alu_flagsW {op : beamc_core.mach.AluOp} {d : Nat} {wa wb : BitVec 64} {f : U32}
    (hl : m.env.logicFlags = true) (hf : AluFlagsNode A E (Reads.ofState m) op wa wb f)
    (hn : f.val ≠ noneIdx) :
    FlagsW A E (Reads.ofState m) f.val (Reads.ofState (m.alu op d wa wb).adv) := by
  cases op with
  | Add =>
    obtain ⟨a, b, hn, ha, hb⟩ := hf
    exact .add hn ha hb rfl rfl rfl
  | Sub =>
    obtain ⟨a, b, hn, ha, hb⟩ := hf
    exact .cmp hn ha hb rfl rfl
  | Mul => exact absurd hf hn
  | And | Or | Xor =>
    obtain ⟨x, z, c, hn, hx, hz, hc⟩ := hf
    have hz' : DenoteW A E (Reads.ofState m) (u z) 0 := by
      have := DenoteW.imm (ar := A) (E := E) (R := Reads.ofState m) hz
      rwa [hc] at this
    refine .cmp hn hx hz' ?_ ?_ <;>
      simp [MState.alu, hl, MState.adv, MState.setFlags, Reads.ofState]

/-- `AluRR op d s`: `[Reg d := x, Flags := f]`. -/
theorem aluRR_effect {op d s} (hop : ops[m.pc]? = some (.AluRR op d s))
    (st : MachStep ops m m') (hl : m.env.logicFlags = true) {r x f : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (aluVal op (m.regs d.val) (m.regs s.val)))
    (hf : AluFlagsNode A E (Reads.ofState m) op (m.regs d.val) (m.regs s.val) f) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩, ⟨.Flags, f⟩] ∧
      m'.pc = m.pc + 1 := by
  obtain rfl := aluRR_post hop st
  refine ⟨StepEffect.regFlags hx ?_ (alu_flagsW hl hf) ?_, by simp [MState.adv]⟩
  · cases op <;> simp [MState.alu, MState.adv, MState.set, MState.setFlags, hr] <;> split <;> rfl
  · cases op <;> simp [MState.alu, MState.adv, MState.set, MState.setFlags] <;> split <;> rfl

/-- `AluRI op d imm`: `[Reg d := x, Flags := f]`, the immediate sign-extended. -/
theorem aluRI_effect {op d imm} (hop : ops[m.pc]? = some (.AluRI op d imm))
    (st : MachStep ops m m') (hl : m.env.logicFlags = true) {r x f : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (aluVal op (m.regs d.val) (imm.bv.signExtend 64)))
    (hf : AluFlagsNode A E (Reads.ofState m) op (m.regs d.val) (imm.bv.signExtend 64) f) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩, ⟨.Flags, f⟩] ∧
      m'.pc = m.pc + 1 := by
  obtain rfl := aluRI_post hop st
  refine ⟨StepEffect.regFlags hx ?_ (alu_flagsW hl hf) ?_, by simp [MState.adv]⟩
  · cases op <;> simp [MState.alu, MState.adv, MState.set, MState.setFlags, hr] <;> split <;> rfl
  · cases op <;> simp [MState.alu, MState.adv, MState.set, MState.setFlags] <;> split <;> rfl

/-- `MulOvf d s`: `[Reg d := x, Flags := NONE]`. -/
theorem mulOvf_effect {d s} (hop : ops[m.pc]? = some (.MulOvf d s)) (st : MachStep ops m m')
    {r x f : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (m.regs d.val * m.regs s.val)) (hf : f.val = noneIdx) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩, ⟨.Flags, f⟩] ∧
      m'.pc = m.pc + 1 := by
  obtain rfl := mulOvf_post hop st
  exact ⟨StepEffect.regFlags hx (by simp [MState.mulOvf, MState.adv, MState.set, hr])
    (fun h => absurd hf h) rfl, rfl⟩

/-- `Shift op d amt`: `[Reg d := x, Flags := NONE]`. -/
theorem shift_effect {op d amt} (hop : ops[m.pc]? = some (.Shift op d amt))
    (st : MachStep ops m m') {r x f : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (shiftVal op (m.regs d.val) (amt.val % 64)))
    (hf : f.val = noneIdx) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩, ⟨.Flags, f⟩] ∧
      m'.pc = m.pc + 1 := by
  obtain rfl := shift_post hop st
  refine ⟨StepEffect.regFlags hx ?_ (fun h => absurd hf h) ?_, ?_⟩ <;>
    simp only [MState.shift] <;> split <;> simp [MState.adv, MState.set, MState.setFlags, hr]

/-- `CmpRR a b`: `[Flags := Sub(x, y)]`. -/
theorem cmpRR_effect {a b} (hop : ops[m.pc]? = some (.CmpRR a b)) (st : MachStep ops m m')
    {f x y : U32} (hn : A[f.val]? = some (.Sub x y))
    (hx : DenoteW A E (Reads.ofState m) (u x) (m.regs a.val))
    (hy : DenoteW A E (Reads.ofState m) (u y) (m.regs b.val)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Flags, f⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := cmpRR_post hop st
  exact ⟨StepEffect.flags rfl (fun _ => .cmp hn hx hy rfl rfl) rfl, rfl⟩

/-- `CmpRI a imm`: `[Flags := Sub(x, y)]`, the immediate sign-extended. -/
theorem cmpRI_effect {a imm} (hop : ops[m.pc]? = some (.CmpRI a imm)) (st : MachStep ops m m')
    {f x y : U32} (hn : A[f.val]? = some (.Sub x y))
    (hx : DenoteW A E (Reads.ofState m) (u x) (m.regs a.val))
    (hy : DenoteW A E (Reads.ofState m) (u y) (imm.bv.signExtend 64)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Flags, f⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := cmpRI_post hop st
  exact ⟨StepEffect.flags rfl (fun _ => .cmp hn hx hy rfl rfl) rfl, rfl⟩

theorem ofState_condition (m : MState) (c : beamc_core.mach.Cond) :
    (Reads.ofState m).condition c = m.condition c := by
  cases c <;> rfl

/-- `SetCC c d`: `[Reg d := x]`, `x = SetCC(c, InFlags, InFlags)` (the condition of the flags
before the step). -/
theorem setCC_effect {c d} (hop : ops[m.pc]? = some (.SetCC c d)) (st : MachStep ops m m')
    {r x : U32} (hr : r.val = d.val)
    (hx : ∀ b, m.condition c = some b → Writes A E (Reads.ofState m) x (boolWord b)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain ⟨b, hb, rfl⟩ := setCC_post hop st
  exact ⟨StepEffect.reg (hx b hb) (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- `LeaSym d sym`: `[Reg d := x]`, `x` denoting the function constant `env.syms sym`. -/
theorem leaSym_effect {d sym} (hop : ops[m.pc]? = some (.LeaSym d sym))
    (st : MachStep ops m m') {r x : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (m.env.syms sym)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := leaSym_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- `PrimDesc d l`: `[Reg d := x]`, `x` denoting `env.prims l`. -/
theorem primDesc_effect {d l} (hop : ops[m.pc]? = some (.PrimDesc d l))
    (st : MachStep ops m m') {r x : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (m.env.prims l)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := primDesc_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- `FloatCmp a b`: `[Flags := NONE]`. -/
theorem floatCmp_effect {a b} (hop : ops[m.pc]? = some (.FloatCmp a b))
    (st : MachStep ops m m') {f : U32} (hf : f.val = noneIdx) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Flags, f⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := floatCmp_post hop st
  exact ⟨StepEffect.flags rfl (fun h => absurd hf h) rfl, rfl⟩

/-- `Label`: no step (absorbed into its neighbours). -/
theorem label_effect {l} (hop : ops[m.pc]? = some (.Label l)) (st : MachStep ops m m') :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := label_post hop st
  exact ⟨StepEffect.none rfl rfl rfl, rfl⟩


/-- `LoadIdx d b i size`: `[Reg d := x]`, `x = in_mem(Add(b, i), size)` denoting the zero-extended
`size`-byte read at `b + i` (V1b `b97c6eb1`). -/
theorem loadIdx_effect {d b i size} (hop : ops[m.pc]? = some (.LoadIdx d b i size))
    (st : MachStep ops m m') {r x : U32} (hr : r.val = d.val)
    (hx : Writes A E (Reads.ofState m) x (m.mem.readSized (m.regs b.val + m.regs i.val) size.val)) :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [⟨.Reg r, x⟩] ∧ m'.pc = m.pc + 1 := by
  obtain rfl := loadIdx_post hop st
  exact ⟨StepEffect.reg hx (by simp [MState.adv, MState.set, hr]) rfl rfl, rfl⟩

/-- `Jmp l` (to a non-cut label): no step; the machine is at `l`. -/
theorem jmp_effect {l} (hop : ops[m.pc]? = some (.Jmp l)) (st : MachStep ops m m') :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [] ∧ LabelAt ops l m'.pc := by
  obtain ⟨k, hk, rfl⟩ := jmp_post hop st
  exact ⟨StepEffect.none rfl rfl rfl, hk⟩

/-- **`Jcc c l`**: a `Branch` on `cond = SetCC(c, InFlags, InFlags)`; no write. The branch the
machine takes is the one `cond`'s word selects: `cond` denotes `boolWord b` for the condition `b`
of the flags before the step, `then` (`l`) when `b`, `else` (the next op) otherwise. -/
theorem jcc_effect {c l} (hop : ops[m.pc]? = some (.Jcc c l)) (st : MachStep ops m m') :
    StepEffect A E (Reads.ofState m) (Reads.ofState m') [] ∧
      ∃ b, (Reads.ofState m).condition c = some b ∧
        (b = true → LabelAt ops l m'.pc) ∧ (b = false → m'.pc = m.pc + 1) := by
  rcases jcc_post hop st with ⟨hc, k, hk, rfl⟩ | ⟨hc, rfl⟩
  · exact ⟨StepEffect.none rfl rfl rfl, true, by rw [ofState_condition, hc],
      fun _ => hk, fun h => absurd h (by decide)⟩
  · exact ⟨StepEffect.none rfl rfl rfl, false, by rw [ofState_condition, hc],
      fun h => absurd h (by decide), fun _ => rfl⟩

end

end BeamcProofs.RouteB.Checker.MachStepEffect
