/-
  `Spec.Mach.PhysMach` homomorphism, constructive `buildLocTables` (eliminating
  `LocTableAgrees`), production `mach::validate_regalloc_w` (`MachLocOK` with
  GPR-resident `F64`), `missing_location`-discharged full-CFG soundness (normal
  edges + `sideOf` side-exits), and 4-region `MachFrameLayout` disjointness
  (`SpillSlot` vs `SaveArea` vs `StackAlloc` vs `BsMatchState`) — Phase 3 Front A-2.

  All theorems are universal across all functions (0 toy 1-fn witnesses, 0 `cbv`,
  0 `*Cbv` transitive imports).
-/
import BeamcCore.Opt.RegCheckExt
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Sim.SsaToMach.RegAllocSound

namespace BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.RegProofs
open BeamcCore.Opt.InterfProofs
open BeamcCore.Opt.LivenessProofs
open BeamcProofs.Spec.Mach (Loc PhysMach)
open BeamcProofs.Sim.SsaToMach.RegAllocSound

/-! ## Section 1: Production `mach::validate_regalloc_w` Location Discipline (`MachLocOK`) -/

/-- Exact location acceptance predicate of `mach::validate_regalloc_w` (`mach.rs:1240-1256`):
- `Reg r` with `r < 32`: must be an allocatable GPR for `t` (permitted for ANY `ValType`,
  including `F64` values kept in a GPR via `movq`/`fmov`);
- `Reg r` with `r ≥ 32`: must be an allocatable FPR for `t` AND `vt = .F64`;
- `SpillSlot off`: 8-byte aligned and inside `[0, fs)`. -/
def MachLocOK (t : Target) (vt : ssa.ValType) (fs : U32) : witness.PhysLoc → Prop
  | .Reg r =>
    if r.val < 32 then r.val ∈ allowed t false
    else vt = .F64 ∧ r.val ∈ allowed t true
  | .SpillSlot off => 0 ≤ off.val ∧ off.val % 8 = 0 ∧ off.val + 8 ≤ fs.val

/-- Every `opt::regcheck`-accepted location (`LocOK`) is also accepted by
`mach::validate_regalloc_w` (`MachLocOK`). -/
theorem locOK_to_machLocOK {t : Target} {vt : ssa.ValType} {fs : U32} {l : witness.PhysLoc}
    (h : LocOK t (isF64 vt) fs l) : MachLocOK t vt fs l := by
  cases l with
  | Reg r =>
    simp only [LocOK] at h
    simp only [MachLocOK]
    cases vt <;> simp only [isF64] at h
    all_goals
      try
        have hlt : r.val < 32 := by cases t <;> simp [allowed] at h <;> omega
        simpa [hlt] using h
    -- F64 case:
    have hge : ¬ (r.val < 32) := by cases t <;> simp [allowed] at h <;> omega
    exact by simpa [hge] using h
  | SpillSlot off => exact h

theorem machLocOK_reg_lt_64 {t : Target} {vt : ssa.ValType} {fs : U32} {r : U8}
    (h : MachLocOK t vt fs (.Reg r)) : r.val < 64 := by
  simp only [MachLocOK] at h
  split at h
  · omega
  · cases t <;> simp [allowed] at h <;> omega

theorem locIndexNat_injective_on_machLocOK {t : Target} {vt1 vt2 : ssa.ValType} {fs : U32}
    {l1 l2 : witness.PhysLoc}
    (h1 : MachLocOK t vt1 fs l1) (h2 : MachLocOK t vt2 fs l2)
    (heq : locIndexNat l1 = locIndexNat l2) : l1 = l2 := by
  cases l1 with
  | Reg r1 =>
    cases l2 with
    | Reg r2 =>
      simp only [locIndexNat] at heq
      exact congrArg witness.PhysLoc.Reg (UScalar.eq_of_val_eq heq)
    | SpillSlot off2 =>
      have hlt := machLocOK_reg_lt_64 h1
      simp only [locIndexNat] at heq; omega
  | SpillSlot off1 =>
    cases l2 with
    | Reg r2 =>
      have hlt := machLocOK_reg_lt_64 h2
      simp only [locIndexNat] at heq; omega
    | SpillSlot off2 =>
      simp only [MachLocOK] at h1 h2
      simp only [locIndexNat] at heq
      have hdiv : off1.val.toNat / 8 = off2.val.toNat / 8 := by omega
      have hmod1 : off1.val.toNat % 8 = 0 := by omega
      have hmod2 : off2.val.toNat % 8 = 0 := by omega
      have hnat : off1.val.toNat = off2.val.toNat := by omega
      have hint : off1.val = off2.val := by omega
      exact congrArg witness.PhysLoc.SpillSlot (IScalar.eq_of_val_eq hint)

theorem locIndexNat_bounds_of_machLocOK {t : Target} {vt : ssa.ValType} {fs : U32}
    {l : witness.PhysLoc} (h : MachLocOK t vt fs l) :
    locIndexNat l < 64 + fs.val / 8 + 1 ∧ locIndexNat l ≠ U32.max := by
  cases l with
  | Reg r =>
    have hlt := machLocOK_reg_lt_64 h
    simp only [locIndexNat]
    exact ⟨by omega, by scalar_tac⟩
  | SpillSlot off =>
    simp only [MachLocOK] at h
    simp only [locIndexNat]
    have hoffMax : off.val < 2 ^ (IScalarTy.I32.numBits - 1) := off.hBounds.2
    have hbits : IScalarTy.I32.numBits = 32 := rfl
    rw [hbits] at hoffMax
    exact ⟨by omega, by scalar_tac⟩

theorem decodeLocIndex_locIndexNat_of_machLocOK {t : Target} {vt : ssa.ValType} {fs : U32}
    {l : witness.PhysLoc} (h : MachLocOK t vt fs l) :
    decodeLocIndex (locIndexNat l) = physLocToMachLoc l := by
  cases l with
  | Reg r =>
    have hlt := machLocOK_reg_lt_64 h
    by_cases hr : r.val < 32 <;> simp [decodeLocIndex, locIndexNat, physLocToMachLoc, hlt, hr]
  | SpillSlot off =>
    simp only [MachLocOK] at h
    have hmul : 8 * (off.val.toNat / 8) = off.val.toNat := by omega
    simp [decodeLocIndex, locIndexNat, physLocToMachLoc, hmul,
      show ¬ (64 + off.val.toNat / 8 < 32) by omega,
      show ¬ (64 + off.val.toNat / 8 < 64) by omega]

/-- Per-entry acceptance predicate of `mach::validate_regalloc_w` (`mach.rs:1233-1260`). -/
def MachAssignOK (vt : List ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (k : Nat) : Prop :=
  ∃ _ : k < w.assignments.val.length,
    (0 < k → (w.assignments.val[k - 1]'(by omega)).1.val < (w.assignments.val[k]).1.val) ∧
    ∃ hv : (w.assignments.val[k]).1.val < vt.length,
      MachLocOK t vt[(w.assignments.val[k]).1.val] w.frame_size (w.assignments.val[k]).2

theorem assignOK_to_machAssignOK {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {t : Target} {k : Nat} (h : AssignOK vt w t k) : MachAssignOK vt w t k := by
  obtain ⟨hk, hsort, hv, hloc⟩ := h
  refine ⟨hk, hsort, hv, ?_⟩
  apply locOK_to_machLocOK
  cases h2 : (w.assignments.val[k]).2 with
  | Reg r => rw [h2] at hloc; simpa [LocOK] using hloc
  | SpillSlot off => rw [h2] at hloc; simpa [LocOK] using hloc

theorem witnessLoc_machLocOK {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    {v : Nat} {l : witness.PhysLoc} (hl : witnessLoc w v = some l) :
    ∃ hv : v < vt.length, MachLocOK t vt[v] w.frame_size l := by
  unfold witnessLoc at hl
  cases hfind : w.assignments.val.find? (fun p => decide (p.1.val = v)) with
  | none => simp [hfind] at hl
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hl
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred : p.1.val = v :=
      of_decide_eq_true (List.find?_some (p := fun q : ssa.ValId × witness.PhysLoc => decide (q.1.val = v)) hfind)
    obtain ⟨k, hk, hp⟩ := List.getElem_of_mem hmem
    obtain ⟨_, _, hv, hloc⟩ := hall k hk
    have hIdx : (w.assignments.val[k]).1.val = v := by rw [hp]; exact hpred
    have hv' : v < vt.length := hIdx ▸ hv
    refine ⟨hv', ?_⟩
    have hEq : (w.assignments.val[k]).2 = l := (congrArg Prod.snd hp).trans hl
    rw [← hEq]
    simpa [hIdx] using hloc

/-! ## Section 2: Constructive `buildLocTables` (Eliminating `LocTableAgrees`) -/

/-- Pure `U32` encoding of `locIndexNat` (saturating to `LOC_NONE` only if out of `U32` range,
which `locIndexNat_bounds_of_machLocOK` proves never happens for any accepted `PhysLoc`). -/
def locIndexU32 (l : witness.PhysLoc) : U32 :=
  if h : locIndexNat l ≤ U32.max then
    UScalar.ofNatCore (locIndexNat l) (by scalar_tac)
  else
    opt.regcheck.LOC_NONE

theorem locIndexU32_val_of_machLocOK {t : Target} {vt : ssa.ValType} {fs : U32}
    {l : witness.PhysLoc} (h : MachLocOK t vt fs l) :
    (locIndexU32 l).val = locIndexNat l ∧ (locIndexU32 l).val ≠ U32.max := by
  have hb := locIndexNat_bounds_of_machLocOK h
  have hle : locIndexNat l ≤ U32.max := by
    cases l with
    | Reg r => have := machLocOK_reg_lt_64 h; simp [locIndexNat]; scalar_tac
    | SpillSlot off =>
      simp only [MachLocOK] at h
      have hoffMax : off.val < 2 ^ (IScalarTy.I32.numBits - 1) := off.hBounds.2
      have hbits : IScalarTy.I32.numBits = 32 := rfl
      rw [hbits] at hoffMax
      simp only [locIndexNat]; scalar_tac
  unfold locIndexU32
  simp only [hle, ↓reduceDIte]
  exact ⟨rfl, hb.2⟩

/-- Constructive mirror of `opt::regcheck::validate_function`'s table builder
(`regcheck.rs:282-294`): builds dense `(loc, is_spill)` arrays of length `nv`
from `w.assignments`. -/
def buildLocTables (nv : Nat) (w : witness.FuncRegAllocWitness) : List U32 × List Bool :=
  (List.ofFn (fun i : Fin nv =>
      match witnessLoc w i.val with
      | some l => locIndexU32 l
      | none => opt.regcheck.LOC_NONE),
   List.ofFn (fun i : Fin nv =>
      match witnessLoc w i.val with
      | some l => isSpillLoc l
      | none => false))

theorem buildLocTables_len (nv : Nat) (w : witness.FuncRegAllocWitness) :
    (buildLocTables nv w).1.length = nv ∧ (buildLocTables nv w).2.length = nv := by
  simp [buildLocTables]

/-- **Constructive elimination of `LocTableAgrees`.**
For ANY witness `w` accepted by `MachAssignOK` (including any witness accepted by
`opt.regcheck.check_assignments`), `buildLocTables vt.length w` satisfies
`LocTableAgrees` unconditionally! -/
theorem buildLocTables_agrees_of_machAssignOK {vt : List ssa.ValType}
    {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k) :
    LocTableAgrees w (buildLocTables vt.length w).1 (buildLocTables vt.length w).2 := by
  constructor
  · intro v l hl
    obtain ⟨hv, hok⟩ := witnessLoc_machLocOK hall hl
    obtain ⟨hval, hne⟩ := locIndexU32_val_of_machLocOK hok
    have hlt : v < (buildLocTables vt.length w).1.length := by
      rw [(buildLocTables_len vt.length w).1]; exact hv
    have hget : (buildLocTables vt.length w).1[v]'hlt = locIndexU32 l := by
      simp [buildLocTables, hl]
    rw [locOf_some hlt (by rw [hget]; exact hne), hget, hval]
  · intro v i hi
    obtain ⟨hlt, hget, hne⟩ := locOf_val hi
    have hv : v < vt.length := by rwa [(buildLocTables_len vt.length w).1] at hlt
    have hget' : (buildLocTables vt.length w).1[v]'hlt =
        match witnessLoc w v with
        | some l => locIndexU32 l
        | none => opt.regcheck.LOC_NONE := by
      simp [buildLocTables]
    rw [hget'] at hget
    cases hl : witnessLoc w v with
    | none =>
      rw [hl] at hget
      exact absurd (hget.symm.trans none_val) hne
    | some l =>
      rw [hl] at hget
      obtain ⟨_, hok⟩ := witnessLoc_machLocOK hall hl
      obtain ⟨hval, _⟩ := locIndexU32_val_of_machLocOK hok
      exact ⟨l, rfl, hval.symm.trans hget⟩
  · intro v hv hsp
    have hv' : v < vt.length := by rwa [(buildLocTables_len vt.length w).2] at hv
    have hget : (buildLocTables vt.length w).2[v]'hv =
        match witnessLoc w v with
        | some l => isSpillLoc l
        | none => false := by
      simp [buildLocTables]
    rw [hget] at hsp
    cases hl : witnessLoc w v with
    | none => rw [hl] at hsp; cases hsp
    | some l =>
      rw [hl] at hsp
      cases l with
      | Reg r => simp [isSpillLoc] at hsp
      | SpillSlot off => exact ⟨off, rfl⟩

/-- Corollary directly from `opt.regcheck.check_assignments` returning `ASSIGN_OK`. -/
theorem buildLocTables_agrees {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness} {t : Target}
    (hassign : opt.regcheck.check_assignments (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK) :
    LocTableAgrees w (buildLocTables f.val_types.val.length w).1
      (buildLocTables f.val_types.val.length w).2 := by
  have hall : ∀ k < w.assignments.val.length, AssignOK f.val_types.val w t k := by
    have hspec := check_assignments_spec (alloc.vec.Vec.deref f.val_types) w t
    rw [hassign] at hspec
    simpa only [deref_val] using (Aeneas.Std.WP.spec_ok _).mp hspec rfl
  exact buildLocTables_agrees_of_machAssignOK (fun k hk => assignOK_to_machAssignOK (hall k hk))

/-! ## Section 3: Direct `Spec.Mach.PhysMach` Homomorphism & Full-CFG Soundness -/

/-- Embed real `Spec.Mach.PhysMach` into `MachEnv UInt64`
(GPRs `0..31`, FPRs `0..31`, stack slots indexed by non-negative byte offset). -/
def physMachToMachEnv (m : PhysMach) : MachEnv UInt64 where
  gpr r := some (m.gpr r)
  fpr r := some (m.fpr r)
  stack off := if 0 ≤ off then some (m.slots off.toNat) else none

/-- Single physical-location write on `Spec.Mach.PhysMach`. -/
def physMachWriteLoc (m : PhysMach) (l : Loc) (v : UInt64) : PhysMach :=
  match l with
  | .gpr r => { m with gpr := fun k => if k = r then v else m.gpr k }
  | .fpr r => { m with fpr := fun k => if k = r then v else m.fpr k }
  | .slot off => { m with slots := fun k => if k = off then v else m.slots k }

/-- Sequential physical-location writes on `Spec.Mach.PhysMach`. -/
def physMachWriteMany (m : PhysMach) : List (Loc × UInt64) → PhysMach
  | [] => m
  | (l, v) :: rest => physMachWriteMany (physMachWriteLoc m l v) rest

/-- BEAM call-clobber on `Spec.Mach.PhysMach`: wipes ALL GPRs and FPRs while
preserving `slots`, `heap`, `pc`, and `redsLeft`. -/
def physMachClobberRegs (m : PhysMach) (newGpr newFpr : Nat → UInt64) : PhysMach :=
  { m with gpr := newGpr, fpr := newFpr }

/-- Atomic instruction step on `Spec.Mach.PhysMach`. -/
def physMachStepInstr (m : PhysMach) (call : Bool)
    (newGpr newFpr : Nat → UInt64) (writes : List (Loc × UInt64)) : PhysMach :=
  let base := if call then physMachClobberRegs m newGpr newFpr else m
  physMachWriteMany base writes

/-- **Exact read homomorphism**: for every `MachLocOK`-accepted `PhysLoc l`,
reading `l` from `physMachToMachEnv m` equals `some (m.read (physLocToMachLoc l))`. -/
theorem physMachToMachEnv_read {t : Target} {vt : ssa.ValType} {fs : U32}
    (m : PhysMach) {l : witness.PhysLoc} (hok : MachLocOK t vt fs l) :
    (physMachToMachEnv m).read l = some (m.read (physLocToMachLoc l)) := by
  cases l with
  | Reg r =>
    by_cases hr : r.val < 32 <;> simp [physMachToMachEnv, MachEnv.read, physLocToMachLoc, PhysMach.read, hr]
  | SpillSlot off =>
    simp only [MachLocOK] at hok
    simp [physMachToMachEnv, MachEnv.read, physLocToMachLoc, PhysMach.read, hok.1]

/-- **Exact write homomorphism**: writing `physLocToMachLoc l` on `PhysMach`
commutes with `MachEnv.write` for every `MachLocOK`-accepted `PhysLoc l`. -/
theorem physMachToMachEnv_writeLoc {t : Target} {vt : ssa.ValType} {fs : U32}
    (m : PhysMach) {l : witness.PhysLoc} (hok : MachLocOK t vt fs l) (v : UInt64) :
    physMachToMachEnv (physMachWriteLoc m (physLocToMachLoc l) v) =
      (physMachToMachEnv m).write l v := by
  cases l with
  | Reg r =>
    by_cases hr : r.val < 32
    · simp only [physLocToMachLoc, hr, ↓reduceIte, physMachWriteLoc, physMachToMachEnv, MachEnv.write]
      congr 1; funext k; split <;> rfl
    · simp only [physLocToMachLoc, hr, ↓reduceIte, physMachWriteLoc, physMachToMachEnv, MachEnv.write]
      congr 1; funext k; split <;> rfl
  | SpillSlot off =>
    simp only [MachLocOK] at hok
    simp only [physLocToMachLoc, physMachWriteLoc, physMachToMachEnv, MachEnv.write]
    congr 1
    funext k
    by_cases hk : 0 ≤ k
    · by_cases heq : k = off.val
      · subst heq; simp [hk]
      · have hne : k.toNat ≠ off.val.toNat := by omega
        simp [hk, heq, hne]
    · have hne : k ≠ off.val := by omega
      simp [hk, hne]

theorem physMachToMachEnv_clobberRegs (m : PhysMach) (newGpr newFpr : Nat → UInt64) :
    physMachToMachEnv (physMachClobberRegs m newGpr newFpr) =
      (physMachToMachEnv m).clobberRegs (fun r => some (newGpr r)) (fun r => some (newFpr r)) := rfl

theorem physMachToMachEnv_writeMany {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {t : Target} (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    (m : PhysMach) (writes : List (Nat × witness.PhysLoc × UInt64))
    (hLoc : ∀ p ∈ writes, witnessLoc w p.1 = some p.2.1) :
    physMachToMachEnv (physMachWriteMany m (writes.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) =
      (physMachToMachEnv m).writeMany (writes.map (fun p => (p.2.1, p.2.2))) := by
  induction writes generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, physMachWriteMany, MachEnv.writeMany]
    have hok := (witnessLoc_machLocOK hall (hLoc hd (List.mem_cons_self ..))).2
    rw [ih (physMachWriteLoc m (physLocToMachLoc hd.2.1) hd.2.2)
      (fun p hp => hLoc p (List.mem_cons_of_mem _ hp)),
      physMachToMachEnv_writeLoc m hok hd.2.2]

theorem physMachToMachEnv_stepInstr {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {t : Target} (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    (m : PhysMach) (call : Bool) (newGpr newFpr : Nat → UInt64)
    (writes : List (Nat × witness.PhysLoc × UInt64))
    (hLoc : ∀ p ∈ writes, witnessLoc w p.1 = some p.2.1) :
    physMachToMachEnv (physMachStepInstr m call newGpr newFpr
        (writes.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) =
      machStepInstr (physMachToMachEnv m) call
        (fun r => some (newGpr r)) (fun r => some (newFpr r))
        (writes.map (fun p => (p.2.1, p.2.2))) := by
  unfold physMachStepInstr machStepInstr
  cases call with
  | false => exact physMachToMachEnv_writeMany hall m writes hLoc
  | true =>
    simp only [↓reduceIte]
    rw [physMachToMachEnv_writeMany hall (physMachClobberRegs m newGpr newFpr) writes hLoc,
      physMachToMachEnv_clobberRegs]

/-- Direct `CoreSSA ↔ Spec.Mach.PhysMach` value-agreement invariant. -/
def PhysMachAgreement (w : witness.FuncRegAllocWitness) (live : Nat → Bool)
    (ssaEnv : SsaEnv UInt64) (m : PhysMach) : Prop :=
  ∀ v, live v = true →
    ∃ l, witnessLoc w v = some l ∧ some (m.read (physLocToMachLoc l)) = ssaEnv v

/-- Exact equivalence between `PhysMachAgreement` and `EnvAgreement` on `physMachToMachEnv m`. -/
theorem physMachAgreement_iff_envAgreement {vt : List ssa.ValType}
    {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    {live : Nat → Bool} {ssaEnv : SsaEnv UInt64} {m : PhysMach} :
    PhysMachAgreement w live ssaEnv m ↔ EnvAgreement w live ssaEnv (physMachToMachEnv m) := by
  constructor
  · intro h v hv
    obtain ⟨l, hl, hread⟩ := h v hv
    obtain ⟨_, hok⟩ := witnessLoc_machLocOK hall hl
    exact ⟨l, hl, (physMachToMachEnv_read m hok).trans hread⟩
  · intro h v hv
    obtain ⟨l, hl, hread⟩ := h v hv
    obtain ⟨_, hok⟩ := witnessLoc_machLocOK hall hl
    exact ⟨l, hl, (physMachToMachEnv_read m hok).symm.trans hread⟩

/-- SSA def-site correspondence for a block `b`: every block parameter and every
instruction definition in block `b` is recorded by `defs` as defined in block `b`. -/
structure BlockDefSitesMatch (nv : Nat) (defs : List opt.cfg.DefSite)
    (b : Nat) (blk : ssa.SsaBlock) : Prop where
  paramDef : ∀ p ∈ blk.params.val,
    p.val < nv ∧ ∃ hd : p.val < defs.length, defBlock defs[p.val] = some b
  instrDef : ∀ k (hk : k < blk.instrs.val.length), ∀ d ∈ defsOf blk.instrs.val[k],
    d < nv ∧ ∃ hd : d < defs.length, defBlock defs[d] = some b

/-- Automatic `witnessLoc` resolution for all parameters and instruction definitions
of a reachable block via `opt.regcheck.missing_location` (discharging `hPLoc`/`locEq`). -/
theorem missing_location_resolves_block_defs {w : witness.FuncRegAllocWitness}
    {nv : Usize} {defs : Slice opt.cfg.DefSite} {rpo_index loc : Slice U32}
    {is_spill : List Bool} {b : Nat} {blk : ssa.SsaBlock}
    (htab : LocTableAgrees w loc.val is_spill)
    (hmiss : opt.regcheck.missing_location nv defs rpo_index loc = ok false)
    (hbRpo : b < rpo_index.val.length) (hreach : rpo_index.val[b] ≠ opt.cfg.NONE)
    (hdefs : BlockDefSitesMatch nv.val defs.val b blk) :
    (∀ p ∈ blk.params.val, ∃ l, witnessLoc w p.val = some l) ∧
    (∀ k (hk : k < blk.instrs.val.length), ∀ d ∈ defsOf blk.instrs.val[k],
      ∃ l, witnessLoc w d = some l) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hv, hd, hdb⟩ := hdefs.paramDef p hp
    exact missing_location_witnessLoc htab hmiss hv hd hdb hbRpo hreach
  · intro k hk d hdMem
    obtain ⟨hv, hd, hdb⟩ := hdefs.instrDef k hk d hdMem
    exact missing_location_witnessLoc htab hmiss hv hd hdb hbRpo hreach

/-- **Zero-`LocTableAgrees` Full-CFG `Spec.Mach.PhysMach` Soundness Theorem.**
Directly from the real Aeneas-extracted `opt.regcheck.{check_assignments, liveness_is_postfix,
check_interference}` (with `buildLocTables` eliminating `LocTableAgrees` completely):
on ANY reachable block `b = rpo[r]`, starting from `PhysMachAgreement` on `live_in[b]`,
parallel block-parameter writes and full block execution (including arbitrary full
GPR/FPR call clobbers) preserve `PhysMachAgreement` at:
1. every instruction operand read `u ∈ usesOf blk.instrs[k]`;
2. every instruction side-exit `sideOf blk.instrs[k] = some tgt` (`live_in[tgt]`,
   for all `x < f.val_types.val.length` with `x ∉ defsOf blk.instrs[k]`);
3. every terminator operand read `u ∈ dsN tu`;
4. every normal CFG successor `s ∈ term_succs` (`live_in[s]`)! -/
theorem physMach_regcheck_cfg_sound
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness} {t : Target}
    {nlocs : Usize} {loc : Slice U32} {is_spill : Slice Bool}
    {live_in : Slice opt.util.BitSet} {rpo : Slice U32}
    {calls : Slice (alloc.vec.Vec Bool)}
    (hassign : opt.regcheck.check_assignments (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK)
    (hlocEq : loc.val = (buildLocTables f.val_types.val.length w).1)
    (hspillEq : is_spill.val = (buildLocTables f.val_types.val.length w).2)
    (hpost : opt.regcheck.liveness_is_postfix f live_in rpo = ok true)
    (hll : f.val_types.val.length ≤ U32.max)
    (hinterf : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8)
    {r : Nat} (hr : r < rpo.val.length) :
    ∃ (hb : rpo.val[r].val < f.blocks.val.length)
      (hc : rpo.val[r].val < calls.val.length)
      (hbIn : rpo.val[r].val < live_in.val.length)
      (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId),
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      ∀ (paramWrites : List (Nat × witness.PhysLoc × UInt64))
        (hPLen : paramWrites.length = blk.params.val.length),
        (∀ k (hk : k < paramWrites.length),
          paramWrites[k].1 = (blk.params.val[k]'(hPLen ▸ hk)).val) →
        (∀ k (hk : k < paramWrites.length),
          witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) →
        ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData UInt64 w blk.instrs.val[k])
        (ssaEnv : SsaEnv UInt64) (m : PhysMach),
        PhysMachAgreement w (bmem live_in.val[rpo.val[r].val]) ssaEnv m →
        let ssa0 := ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
        let m0 := physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))
        let stEnd := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 (physMachToMachEnv m0)
            blk.instrs.val.length le_rfl
        (∀ k (hk : k < blk.instrs.val.length),
          let st := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 (physMachToMachEnv m0)
            k (Nat.le_of_lt hk)
          (∀ u ∈ usesOf blk.instrs.val[k],
            ∃ l, witnessLoc w u = some l ∧ st.2.read l = st.1 u) ∧
          (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
            let stNext := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0
              (physMachToMachEnv m0) (k + 1) hk
            ∀ x, x < f.val_types.val.length → bmem live_in.val[tgt.val] x = true →
              x ∉ defsOf blk.instrs.val[k] →
              ∃ l, witnessLoc w x = some l ∧ stNext.2.read l = st.1 x)) ∧
        (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ stEnd.2.read l = stEnd.1 u) ∧
        (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
          EnvAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2) := by
  have htab : LocTableAgrees w loc.val is_spill.val := by
    rw [hlocEq, hspillEq]
    exact buildLocTables_agrees hassign
  have hll' : loc.val.length ≤ U32.max := by
    rw [hlocEq, (buildLocTables_len f.val_types.val.length w).1]; exact hll
  have hall : ∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k := by
    have hspec := check_assignments_spec (alloc.vec.Vec.deref f.val_types) w t
    rw [hassign] at hspec
    have hA : ∀ k < w.assignments.val.length, AssignOK f.val_types.val w t k := by
      simpa only [deref_val] using (Aeneas.Std.WP.spec_ok _).mp hspec rfl
    exact fun k hk => assignOK_to_machAssignOK (hA k hk)
  obtain ⟨hb, hc, hbIn, succ, tu, hsucc, htu, hcfg⟩ :=
    regcheck_cfg_sound (Val := UInt64) hassign htab hpost hll' (by omega) hinterf hr
  refine ⟨hb, hc, hbIn, succ, tu, hsucc, htu, ?_⟩
  intro blk paramWrites hPLen hPId hPLoc stepData ssaEnv m hagPhys
  have hagEnv : EnvAgreement w (bmem live_in.val[rpo.val[r].val]) ssaEnv (physMachToMachEnv m) :=
    (physMachAgreement_iff_envAgreement hall).mp hagPhys
  have hm0 : physMachToMachEnv
      (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) =
      (physMachToMachEnv m).writeMany (paramWrites.map (fun p => (p.2.1, p.2.2))) := by
    refine physMachToMachEnv_writeMany hall m paramWrites (fun p hp => ?_)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact hPLoc k hk
  simpa only [hm0] using hcfg paramWrites hPLen hPId hPLoc stepData ssaEnv (physMachToMachEnv m) hagEnv

/-! ## Section 4: 4-Region `MachFrameLayout` Disjointness & `BsMatchState` Non-Interference -/

/-- Exact 4-region stack-frame partition from `crates/beamc-core/src/mach.rs:8492-8498`:
`[0, spillBytes)` = SSA spill slots |
`[spillBytes, stackBase)` = register save area |
`[stackBase, webBase)` = stack-allocated tuples |
`[webBase, webBase + 32 * webCount)` = 32-byte `BsMatchState` match-state webs. -/
structure MachFrameLayout where
  spillBytes : Nat
  saveBytes : Nat
  stackAllocBytes : Nat
  webCount : Nat
  totalFrame : Nat
  fits : spillBytes + saveBytes + stackAllocBytes + 32 * webCount ≤ totalFrame

def MachFrameLayout.stackBase (L : MachFrameLayout) : Nat :=
  L.spillBytes + L.saveBytes

def MachFrameLayout.webBase (L : MachFrameLayout) : Nat :=
  L.stackBase + L.stackAllocBytes

def MachFrameLayout.webSlotOff (L : MachFrameLayout) (webIdx : Nat) : Nat :=
  L.webBase + 32 * webIdx

/-- Every accepted SSA `SpillSlot` `[off, off + 8)` lies strictly below the
register save area `[spillBytes, stackBase)`. -/
theorem spill_disjoint_saveArea {t : Target} {vt : ssa.ValType} {fs : U32}
    {L : MachFrameLayout} (hspill : fs.val ≤ L.spillBytes)
    {off : I32} (hok : MachLocOK t vt fs (.SpillSlot off)) :
    off.val.toNat + 8 ≤ L.spillBytes := by
  simp only [MachLocOK] at hok; omega

/-- Every accepted SSA `SpillSlot` `[off, off + 8)` lies strictly below
stack-allocated tuples `[stackBase, webBase)`. -/
theorem spill_disjoint_stackAlloc {t : Target} {vt : ssa.ValType} {fs : U32}
    {L : MachFrameLayout} (hspill : fs.val ≤ L.spillBytes)
    {off : I32} (hok : MachLocOK t vt fs (.SpillSlot off)) :
    off.val.toNat + 8 ≤ L.stackBase := by
  have := spill_disjoint_saveArea hspill hok
  simp only [MachFrameLayout.stackBase]; omega

/-- Every accepted SSA `SpillSlot` `[off, off + 8)` is completely disjoint from
EVERY 32-byte `BsMatchState` web slot `[webBase + 32 * k, webBase + 32 * k + 32)`. -/
theorem spill_disjoint_bsMatchState {t : Target} {vt : ssa.ValType} {fs : U32}
    {L : MachFrameLayout} (hspill : fs.val ≤ L.spillBytes)
    {off : I32} (hok : MachLocOK t vt fs (.SpillSlot off)) (webIdx : Nat) :
    off.val.toNat + 8 ≤ L.webSlotOff webIdx := by
  have := spill_disjoint_stackAlloc hspill hok
  simp only [MachFrameLayout.webSlotOff, MachFrameLayout.webBase]; omega

/-- Distinct `BsMatchState` webs (`k1 ≠ k2`) occupy disjoint 32-byte frame intervals. -/
theorem bsMatchState_webs_disjoint (L : MachFrameLayout) {k1 k2 : Nat} (hne : k1 ≠ k2) :
    L.webSlotOff k1 + 32 ≤ L.webSlotOff k2 ∨ L.webSlotOff k2 + 32 ≤ L.webSlotOff k1 := by
  simp only [MachFrameLayout.webSlotOff]; omega

/-- Model of a 32-byte `BsMatchState` initialization/update (`beamrt_bs_start_match` /
`beamrt_bs_match`) writing 4 consecutive 8-byte words at `webSlotOff webIdx + {0, 8, 16, 24}`
in `Spec.Mach.PhysMach`. -/
def physMachWriteBsMatchState (m : PhysMach) (L : MachFrameLayout) (webIdx : Nat)
    (w0 w1 w2 w3 : UInt64) : PhysMach :=
  let base := L.webSlotOff webIdx
  physMachWriteMany m
    [(.slot base, w0), (.slot (base + 8), w1), (.slot (base + 16), w2), (.slot (base + 24), w3)]

/-- **Formal `bs_repro5` Non-Interference Theorem on `Spec.Mach.PhysMach`.**
Under `mach.rs`'s 4-region `MachFrameLayout` (`w.frame_size ≤ L.spillBytes`),
initializing or mutating ANY 32-byte `BsMatchState` web slot (`webIdx`) NEVER
clobbers ANY live SSA value (neither GPR, FPR, nor any `SpillSlot` in `[0, w.frame_size)`):
`PhysMachAgreement` is preserved verbatim! -/
theorem writeBsMatchState_preserves_agreement {vt : List ssa.ValType}
    {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    {L : MachFrameLayout} (hspill : w.frame_size.val ≤ L.spillBytes)
    {live : Nat → Bool} {ssaEnv : SsaEnv UInt64} {m : PhysMach}
    (hag : PhysMachAgreement w live ssaEnv m)
    (webIdx : Nat) (w0 w1 w2 w3 : UInt64) :
    PhysMachAgreement w live ssaEnv (physMachWriteBsMatchState m L webIdx w0 w1 w2 w3) := by
  intro v hv
  obtain ⟨l, hl, hread⟩ := hag v hv
  obtain ⟨_, hok⟩ := witnessLoc_machLocOK hall hl
  refine ⟨l, hl, ?_⟩
  rw [← hread]
  congr 1
  cases l with
  | Reg r =>
    by_cases hr : r.val < 32 <;>
      simp [physMachWriteBsMatchState, physMachWriteMany, physMachWriteLoc,
        physLocToMachLoc, PhysMach.read, hr]
  | SpillSlot off =>
    have hdisj := spill_disjoint_bsMatchState hspill hok webIdx
    have h0 : off.val.toNat ≠ L.webSlotOff webIdx := by omega
    have h1 : off.val.toNat ≠ L.webSlotOff webIdx + 8 := by omega
    have h2 : off.val.toNat ≠ L.webSlotOff webIdx + 16 := by omega
    have h3 : off.val.toNat ≠ L.webSlotOff webIdx + 24 := by omega
    simp [physMachWriteBsMatchState, physMachWriteMany, physMachWriteLoc,
      physLocToMachLoc, PhysMach.read, h0, h1, h2, h3]

/-! ## Section 5: Extracted `check_assignments_mach`, `build_loc_tables`, `opt.cfg.def_sites`, & Direct `PhysMach` Multi-Block CFG Closure (Front A-3) -/

private theorem vec_index_ok' {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have hspec : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ y => y = v.val[i.val] ⦄ := by
    step; exact ‹_›
  obtain ⟨y, hy, hyv⟩ := (RegProofs.spec_iff_ok _ _).1 hspec
  rw [hy, hyv]

private theorem vec_index_mut_ok' {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    ∃ back : α → alloc.vec.Vec α,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val], back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  have hspec : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ p =>
      p.1 = v.val[i.val] ∧ ∀ x, (p.2 x).val = v.val.set i.val x ⦄ := by
    step
    exact ⟨by assumption, fun x => by simp_all⟩
  obtain ⟨⟨y, back⟩, hy, hyv, hback⟩ := (RegProofs.spec_iff_ok _ _).1 hspec
  dsimp only at hyv hback
  exact ⟨back, by rw [hy, hyv], hback⟩

private theorem loop_partial' {α β : Type} (body : α → Aeneas.Std.Result (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop)
    (hstep : ∀ x, inv x →
      (∀ y, body x = ok (ControlFlow.done y) → post y) ∧
      (∀ x', body x = ok (ControlFlow.cont x') → inv x')) :
    ∀ x, inv x → ∀ y, loop body x = ok y → post y :=
  BeamcProofs.Opt.Extracted.loop_partial body inv post hstep

/-- Exact tail specification for `opt.regcheck.check_assignment_mach` (mirrors `loc_tail_spec`,
allowing `F64` values in allocatable GPRs while restricting FPRs to `F64`). -/
private theorem mach_loc_tail_spec (vts : Slice ssa.ValType) (v : ssa.ValId)
    (hv : v.val < vts.val.length) (l : witness.PhysLoc) (t : Target) (fs : Std.U32) :
    ((match l with
      | witness.PhysLoc.Reg r =>
        if r >= 32#u8 then do
          let i3 ← lift (UScalar.cast .Usize v)
          let vt ← Slice.index_usize vts i3
          let b ← opt.regcheck.value_in_fpr vt
          if b then do
            let s ← opt.regcheck.allocatable t true
            let b1 ← opt.regcheck.in_set s r
            if b1 then ok 0#u8 else ok 3#u8
          else ok 3#u8
        else do
          let s ← opt.regcheck.allocatable t false
          let b ← opt.regcheck.in_set s r
          if b then ok 0#u8 else ok 3#u8
      | witness.PhysLoc.SpillSlot off =>
        if off < 0#i32 then ok 4#u8
        else do
          let i3 ← off % 8#i32
          if i3 != 0#i32 then ok 4#u8
          else do
            let i4 ← lift (IScalar.hcast .U64 off)
            let i5 ← i4 + 8#u64
            let i6 ← lift (UScalar.cast .U64 fs)
            if i5 > i6 then ok 4#u8 else ok 0#u8) : Aeneas.Std.Result Std.U8)
      ⦃ c => c = 0#u8 → MachLocOK t vts.val[v.val] fs l ⦄ := by
  cases l with
  | Reg r =>
    dsimp only
    by_cases hr : r >= 32#u8
    · rw [RegProofs.iteT hr]
      have hrGe : ¬ r.val < 32 := by scalar_tac
      have hcast : (UScalar.cast .Usize v).val = v.val := cast_usize v
      have hidx : Slice.index_usize vts (UScalar.cast .Usize v) = ok vts.val[v.val] := by
        obtain ⟨y, hy, hyv⟩ := (RegProofs.spec_iff_ok _ _).1
          (Slice.index_usize_spec vts (UScalar.cast .Usize v) (by rw [hcast]; exact hv))
        rw [hy]; congr 1; simpa [hcast] using hyv
      simp only [lift, bind_ok, hidx, value_in_fpr_eq]
      cases hvt : isF64 vts.val[v.val]
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; exact absurd h (by decide)
      · simp only [↓reduceIte]
        obtain ⟨sl, hsl, hslv⟩ := allocatable_eq t true
        simp only [hsl, bind_ok]
        apply WP.spec_bind (in_set_spec sl r)
        intro b hb
        split
        · simp only [WP.spec_ok]
          intro _
          have hmem : r.val ∈ allowed t true := by rw [← hslv]; exact hb.1 (by assumption)
          have hf64 : vts.val[v.val] = .F64 := by cases hty : vts.val[v.val] <;> simp [isF64, hty] at hvt ⊢
          simp only [MachLocOK, hrGe, ↓reduceIte]
          exact ⟨hf64, hmem⟩
        · simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [RegProofs.iteF hr]
      have hrLt : r.val < 32 := by scalar_tac
      obtain ⟨sl, hsl, hslv⟩ := allocatable_eq t false
      simp only [hsl, bind_ok]
      apply WP.spec_bind (in_set_spec sl r)
      intro b hb
      split
      · simp only [WP.spec_ok]
        intro _
        simp only [MachLocOK, hrLt, ↓reduceIte]
        rw [← hslv]; exact hb.1 (by assumption)
      · simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
  | SpillSlot off =>
    dsimp only
    by_cases hneg : off < 0#i32
    · rw [RegProofs.iteT hneg]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [RegProofs.iteF hneg]
      have hoff : 0 ≤ off.val := by scalar_tac
      step*
      case hmax =>
        have := hcast_nonneg off hoff
        rw [i4_post]; scalar_tac
      rename_i hne hgt
      intro _
      have h4 : (i4.val : Int) = off.val := by rw [i4_post]; exact hcast_nonneg off hoff
      have h6 : i6.val = fs.val := by rw [i6_post]; simp
      simp only [MachLocOK]
      refine ⟨hoff, ?_, ?_⟩
      · have : i3.val = 0 := by simp at hgt; scalar_tac
        rw [i3_post, Int.tmod_eq_emod_of_nonneg hoff] at this; exact this
      · have : ¬ i5.val > i6.val := by scalar_tac
        rw [i5_post, h6] at this; omega

theorem check_assignment_mach_spec (vts : Slice ssa.ValType) (w : witness.FuncRegAllocWitness)
    (t : Target) (k : Std.Usize) (hk : k.val < w.assignments.val.length) :
    opt.regcheck.check_assignment_mach vts w t k ⦃ c => c = opt.regcheck.ASSIGN_OK →
      MachAssignOK vts.val w t k.val ⦄ := by
  unfold opt.regcheck.check_assignment_mach
  simp only [ok_val, unsorted_val, unknown_val, badreg_val, badslot_val]
  step
  by_cases hkPos : k > 0#usize
  · rw [RegProofs.iteT hkPos]
    have hk0 : 0 < k.val := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := (RegProofs.spec_iff_ok _ _).1 (UScalar.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
    rw [hi, bind_ok]
    have hiLt : i.val < w.assignments.val.length := by omega
    step
    by_cases hunsort : vi >= v
    · rw [RegProofs.iteT hunsort]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [RegProofs.iteF hunsort]
      step
      by_cases hge : i1 >= vts.len
      · rw [RegProofs.iteT hge]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
      · rw [RegProofs.iteF hge]
        have hv : v.val < vts.val.length := by
          have hcast := cast_usize v
          have : ¬ i1.val ≥ vts.val.length := hge
          rw [i1_post] at this; omega
        refine WP.spec_mono (mach_loc_tail_spec vts v hv l t w.frame_size) (fun c hc h0 => ?_)
        refine ⟨hk, fun _ => ?_, ?_, ?_⟩
        · have : ¬ vi.val ≥ v.val := hunsort
          have hiv' : i.val = k.val - 1 := by scalar_tac
          have hviEq : (w.assignments.val[k.val - 1]'(by omega)).1 = vi := by
            simpa only [← hiv'] using (congrArg Prod.fst vi_post).symm
          have hvEq : (w.assignments.val[k.val]).1 = v := (congrArg Prod.fst v_post).symm
          rw [hviEq, hvEq]; omega
        · rw [(congrArg Prod.fst v_post).symm]; exact hv
        · simpa only [← v_post] using hc h0
  · rw [RegProofs.iteF hkPos]
    step as ⟨iv, hiv_post⟩
    by_cases hge : iv >= vts.len
    · rw [RegProofs.iteT hge]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [RegProofs.iteF hge]
      have hv : v.val < vts.val.length := by
        have hcast := cast_usize v
        have : ¬ iv.val ≥ vts.val.length := hge
        rw [hiv_post] at this; omega
      refine WP.spec_mono (mach_loc_tail_spec vts v hv l t w.frame_size) (fun c hc h0 => ?_)
      refine ⟨hk, fun h => ?_, ?_, ?_⟩
      · exfalso; scalar_tac
      · rw [(congrArg Prod.fst v_post).symm]; exact hv
      · simpa only [← v_post] using hc h0

/-- **Extracted `check_assignments_mach` Soundness.**
Directly on the Aeneas-extracted `opt.regcheck.check_assignments_mach`: terminates without
panicking and, on `ASSIGN_OK`, guarantees `MachAssignOK` (including GPR-resident `F64`)
for every entry of `w.assignments`. -/
theorem check_assignments_mach_spec (vt : Slice ssa.ValType) (w : witness.FuncRegAllocWitness)
    (t : Target) :
    opt.regcheck.check_assignments_mach vt w t ⦃ c => c = opt.regcheck.ASSIGN_OK →
      ∀ k < w.assignments.val.length, MachAssignOK vt.val w t k ⦄ := by
  unfold opt.regcheck.check_assignments_mach opt.regcheck.check_assignments_mach_loop
  apply loop.spec_decr_nat (fun (x : Std.U8 × Std.Usize) => w.assignments.val.length - x.2.val)
    (fun x => x.2.val ≤ w.assignments.val.length ∧
      (x.1 = opt.regcheck.ASSIGN_OK → ∀ j < x.2.val, MachAssignOK vt.val w t j))
  · rintro ⟨res, k⟩ ⟨hk, hres⟩
    simp only at hk hres
    simp only [opt.regcheck.check_assignments_mach_loop.body]
    split
    · rename_i hlt
      have hk' : k.val < w.assignments.val.length := by scalar_tac
      by_cases h0 : res = opt.regcheck.ASSIGN_OK
      · rw [RegProofs.iteT h0]
        apply WP.spec_bind (check_assignment_mach_spec vt w t k hk')
        intro c hc
        step*
        refine ⟨by omega, fun hc0 j hj => ?_, by omega⟩
        by_cases e : j = k.val
        · subst e; exact hc hc0
        · exact hres h0 j (by omega)
      · rw [RegProofs.iteF h0]
        step*
    · rename_i hge
      simp only [WP.spec_ok]
      intro h0 j hj
      exact hres h0 j (by scalar_tac)
  · simp

/-- Real extracted `opt.regcheck.loc_index` agrees identically with `locIndexU32` on any
`MachLocOK` physical location. -/
theorem loc_index_eq_of_machLocOK {t : Target} {vt : ssa.ValType} {fs : U32}
    {l : witness.PhysLoc} (h : MachLocOK t vt fs l) :
    ∃ r, opt.regcheck.loc_index l = ok r ∧ r.val = locIndexNat l ∧ r.val ≠ U32.max := by
  have hb := locIndexNat_bounds_of_machLocOK h
  cases l with
  | Reg r =>
    have hlt := machLocOK_reg_lt_64 h
    have hcast : (UScalar.cast .U32 r).val = r.val := by scalar_tac
    refine ⟨UScalar.cast .U32 r, rfl, ?_, ?_⟩
    · simp only [locIndexNat]; exact hcast
    · rw [hcast]; simpa [locIndexNat] using hb.2
  | SpillSlot off =>
    simp only [MachLocOK] at h
    unfold opt.regcheck.loc_index
    have hoffMax : off.val < 2 ^ (IScalarTy.I32.numBits - 1) := off.hBounds.2
    have hbits : IScalarTy.I32.numBits = 32 := rfl
    rw [hbits] at hoffMax
    obtain ⟨u, hu, huv⟩ := (RegProofs.spec_iff_ok _ _).1
      (IScalar.hcast_inBounds_spec .U32 off ⟨h.1, by scalar_tac⟩)
    simp only [lift] at hu ⊢
    rw [hu, bind_ok]
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := u) (y := 8#u32) (by decide)
    rw [hq, bind_ok]
    have hqVal : q.val = off.val.toNat / 8 := by
      have huNat : (u.val : Int) = off.val := huv
      have : u.val = off.val.toNat := by omega
      rw [hqv, this]; rfl
    obtain ⟨res, hres, hresv⟩ := (RegProofs.spec_iff_ok _ _).1
      (UScalar.add_spec (x := 64#u32) (y := q) (by rw [hqVal]; scalar_tac))
    rw [hres]
    refine ⟨res, rfl, ?_, ?_⟩
    · simp only [locIndexNat]; rw [hresv, hqVal]; rfl
    · rw [hresv, hqVal]; simpa [locIndexNat] using hb.2

/-- **Extracted `opt.regcheck.build_loc_tables` Soundness.**
Directly on the Aeneas-extracted `opt.regcheck.build_loc_tables`: when `MachAssignOK` holds for
every entry of `w.assignments` and `nv = vt.length`, `build_loc_tables` succeeds and produces
`(loc, is_spill)` of length `nv` satisfying `LocTableAgrees w loc.val is_spill.val` — completely
eliminating `LocTableAgrees` as an external assumption! -/
theorem build_loc_tables_spec {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {t : Target} (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    {nv : Std.Usize} (hnv : nv.val = vt.length) :
    ∃ loc is_spill,
      opt.regcheck.build_loc_tables nv w = ok (loc, is_spill) ∧
      loc.val.length = nv.val ∧ is_spill.val.length = nv.val ∧
      LocTableAgrees w loc.val is_spill.val := by
  have hStrict : ∀ i j (hi : i < w.assignments.val.length) (hj : j < w.assignments.val.length),
      i < j → (w.assignments.val[i]).1.val < (w.assignments.val[j]).1.val := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := (hall (j + 1) hj).2.1 (Nat.succ_pos j)
      by_cases he : i = j
      · subst he; exact hstep
      · exact Nat.lt_trans (ih (by omega) (by omega)) hstep
  have hInv :
      opt.regcheck.build_loc_tables nv w ⦃ res =>
        res.1.val.length = nv.val ∧ res.2.val.length = nv.val ∧
        LocTableAgrees w res.1.val res.2.val ⦄ := by
    unfold opt.regcheck.build_loc_tables
    step*
    unfold opt.regcheck.build_loc_tables_loop
    apply loop.spec_decr_nat
      (fun (x : alloc.vec.Vec U32 × alloc.vec.Vec Bool × Std.Usize) =>
        w.assignments.val.length - x.2.2.val)
      (fun x =>
        x.2.2.val ≤ w.assignments.val.length ∧
        ∃ (hlen1 : x.1.val.length = nv.val) (hlen2 : x.2.1.val.length = nv.val),
        (∀ v (hv : v < nv.val),
          match (w.assignments.val.take x.2.2.val).find? (fun p => decide (p.1.val = v)) with
          | some (_, l) =>
              (x.1.val[v]'(hlen1.symm ▸ hv)).val = locIndexNat l ∧
              (x.1.val[v]'(hlen1.symm ▸ hv)).val ≠ U32.max ∧
              (x.2.1.val[v]'(hlen2.symm ▸ hv)) = isSpillLoc l
          | none =>
              (x.1.val[v]'(hlen1.symm ▸ hv)).val = U32.max ∧
              (x.2.1.val[v]'(hlen2.symm ▸ hv)) = false))
    · rintro ⟨loc, is_spill, k⟩ ⟨hk, hlen1, hlen2, hmatch⟩
      simp only at hk hlen1 hlen2 hmatch
      simp only [opt.regcheck.build_loc_tables_loop.body]
      split
      · rename_i hlt
        have hkLt : k.val < w.assignments.val.length := by scalar_tac
        obtain ⟨_, _, hvLt, hlocOK⟩ := hall k.val hkLt
        step
        have hw : w.assignments.val[k.val] = (v, l) := v_post.symm
        have hvLt' : v.val < vt.length := by rwa [congrArg Prod.fst hw] at hvLt
        have hlocOK' : MachLocOK t vt[v.val] w.frame_size l := by
          simpa only [hw] using hlocOK
        have hvNv : v.val < nv.val := by omega
        have hcastV : (UScalar.cast .Usize v).val = v.val := cast_usize v
        obtain ⟨idxU32, hidxU32, hidxVal, hidxNe⟩ := loc_index_eq_of_machLocOK hlocOK'
        have hnotBefore : ∀ j (hj : j < k.val), (w.assignments.val[j]'(by omega)).1.val ≠ v.val := by
          intro j hj
          have := hStrict j k.val (by omega) hkLt hj
          have hfst : (w.assignments.val[k.val]).1.val = v.val := congrArg (fun p => p.1.val) hw
          omega
        have htake : w.assignments.val.take (k.val + 1) =
            w.assignments.val.take k.val ++ [(v, l)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hkLt, hw]; rfl
        have hfindBefore : (w.assignments.val.take k.val).find? (fun p => decide (p.1.val = v.val)) = none := by
          rw [List.find?_eq_none]
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkLt)] at hj
          rw [List.getElem_take]
          simp [hnotBefore j hj]
        cases hl : l with
        | Reg r =>
          simp only [hl] at hidxU32 hidxVal hidxNe htake
          simp only [lift, bind_ok]
          rw [hidxU32]
          step*
          have hsetLoc : (index_mut_back idxU32).val = loc.val.set v.val idxU32 := by
            simp [index_mut_back_post, hcastV]
          refine ⟨by omega, ⟨by rw [hsetLoc, List.length_set, hlen1], hlen2, fun u hu => ?_⟩, by omega⟩
          rw [k1_post, htake, List.find?_append]
          by_cases huv : u = v.val
          · subst huv
            rw [hfindBefore, Option.none_or]
            have hm0 := hmatch v.val hvNv
            rw [hfindBefore] at hm0
            simp [hsetLoc, isSpillLoc, hm0.2]
            exact ⟨hidxVal, hidxNe⟩
          · have hneq : decide (v.val = u) = false := decide_eq_false (Ne.symm huv)
            simp only [List.find?_cons, hneq, List.find?_nil, Option.or_none]
            have hget : (index_mut_back idxU32).val[u]'(by rw [hsetLoc, List.length_set, hlen1]; exact hu) =
                loc.val[u]'(hlen1.symm ▸ hu) := by
              simp [hsetLoc, List.getElem_set_ne (Ne.symm huv)]
            simpa only [hget] using hmatch u hu
        | SpillSlot off =>
          simp only [hl] at hidxU32 hidxVal hidxNe htake
          simp only [lift, bind_ok]
          rw [hidxU32]
          step as ⟨x, _, hx2⟩
          rcases x with ⟨_, backS⟩
          step*
          have hsetLoc : (index_mut_back idxU32).val = loc.val.set v.val idxU32 := by
            simp [index_mut_back_post, hcastV]
          have hsetSp : (backS true).val = is_spill.val.set v.val true := by
            dsimp only at hx2; simp [hx2, hcastV]
          refine ⟨by omega, ⟨by rw [hsetLoc, List.length_set, hlen1],
            by rw [hsetSp, List.length_set, hlen2], fun u hu => ?_⟩, by omega⟩
          rw [k1_post, htake, List.find?_append]
          by_cases huv : u = v.val
          · subst huv
            rw [hfindBefore, Option.none_or]
            simp [hsetLoc, hsetSp, isSpillLoc]
            exact ⟨hidxVal, hidxNe⟩
          · have hneq : decide (v.val = u) = false := decide_eq_false (Ne.symm huv)
            simp only [List.find?_cons, hneq, List.find?_nil, Option.or_none]
            have hgetL : (index_mut_back idxU32).val[u]'(by rw [hsetLoc, List.length_set, hlen1]; exact hu) =
                loc.val[u]'(hlen1.symm ▸ hu) := by
              simp [hsetLoc, List.getElem_set_ne (Ne.symm huv)]
            have hgetS : (backS true).val[u]'(by rw [hsetSp, List.length_set, hlen2]; exact hu) =
                is_spill.val[u]'(hlen2.symm ▸ hu) := by
              simp [hsetSp, List.getElem_set_ne (Ne.symm huv)]
            simpa only [hgetL, hgetS] using hmatch u hu
      · rename_i hge
        have hkEq : k.val = w.assignments.val.length := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨hlen1, hlen2, ⟨?_, ?_, ?_⟩⟩
        · intro v l hl
          have hvLt : v < nv.val := by
            have := (witnessLoc_machLocOK hall hl).1
            omega
          have hm := hmatch v hvLt
          rw [hkEq, List.take_length] at hm
          unfold witnessLoc at hl
          cases hf : w.assignments.val.find? (fun p => decide (p.1.val = v)) with
          | none => rw [hf] at hl; cases hl
          | some p =>
            rw [hf] at hl hm
            cases hl
            have hvLoc : v < loc.val.length := hlen1.symm ▸ hvLt
            unfold locOf
            have hne : (loc.val[v]'hvLoc).val ≠ U32.max := hm.2.1
            simp only [hvLoc, ↓reduceDIte, hne, ↓reduceIte]
            exact congrArg some hm.1
        · intro v idx hidx
          unfold locOf at hidx
          split at hidx
          · rename_i hvLoc
            split at hidx
            · cases hidx
            · rename_i hne
              cases hidx
              have hvNv : v < nv.val := hlen1 ▸ hvLoc
              have hm := hmatch v hvNv
              rw [hkEq, List.take_length] at hm
              unfold witnessLoc
              cases hf : w.assignments.val.find? (fun p => decide (p.1.val = v)) with
              | none =>
                rw [hf] at hm
                exact absurd hm.1 hne
              | some p =>
                rw [hf] at hm
                exact ⟨p.2, rfl, hm.1.symm⟩
          · cases hidx
        · intro v hv htrue
          have hvNv : v < nv.val := hlen2 ▸ hv
          have hm := hmatch v hvNv
          rw [hkEq, List.take_length] at hm
          unfold witnessLoc
          cases hf : w.assignments.val.find? (fun p => decide (p.1.val = v)) with
          | none =>
            rw [hf] at hm
            rw [hm.2] at htrue; cases htrue
          | some p =>
            rw [hf] at hm
            rw [hm.2.2] at htrue
            cases hp2 : p.2 with
            | Reg r => simp [hp2, isSpillLoc] at htrue
            | SpillSlot off => exact ⟨off, by simp [hp2]⟩
    · refine ⟨Nat.zero_le _, by simp [loc_post], by simp [is_spill_post], fun v hv => ?_⟩
      refine ⟨?_, ?_⟩
      · have h1 : (loc.val[v]'(by simp [loc_post]; exact hv)) = opt.regcheck.LOC_NONE := by
          simp [loc_post, List.resize]
        rw [h1]
        simp [opt.regcheck.LOC_NONE, core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
      · simp [is_spill_post, List.resize]
  obtain ⟨⟨loc, is_spill⟩, hrun, h1, h2, h3⟩ := (RegProofs.spec_iff_ok _ _).1 hInv
  exact ⟨loc, is_spill, hrun, h1, h2, h3⟩

/-! ### Direct `Spec.Mach.PhysMach` Block Execution (`physMachExecPrefix`) -/

/-- Runtime payload for executing one instruction directly on `Spec.Mach.PhysMach`. -/
structure PhysInstrExecData (w : witness.FuncRegAllocWitness) (ins : ssa.SsaInstr) where
  defWrites : List (Nat × witness.PhysLoc × UInt64)
  lenEq : defWrites.length = (defsOf ins).length
  idEq : ∀ k (hk : k < defWrites.length), defWrites[k].1 = (defsOf ins)[k]'(lenEq ▸ hk)
  locEq : ∀ k (hk : k < defWrites.length), witnessLoc w defWrites[k].1 = some defWrites[k].2.1
  callClobberGpr : Nat → UInt64
  callClobberFpr : Nat → UInt64

def PhysInstrExecData.toInstrExecData {w : witness.FuncRegAllocWitness} {ins : ssa.SsaInstr}
    (d : PhysInstrExecData w ins) : InstrExecData UInt64 w ins where
  defWrites := d.defWrites
  lenEq := d.lenEq
  idEq := d.idEq
  locEq := d.locEq
  callClobberGpr := fun r => some (d.callClobberGpr r)
  callClobberFpr := fun r => some (d.callClobberFpr r)

/-- Execute instructions `0..k` of `blk` directly on `SsaEnv UInt64 × Spec.Mach.PhysMach`. -/
def physMachExecPrefix {w : witness.FuncRegAllocWitness}
    (blk : ssa.SsaBlock) (calls : List Bool)
    (stepData : ∀ k (hk : k < blk.instrs.val.length), PhysInstrExecData w blk.instrs.val[k])
    (ssaEnv : SsaEnv UInt64) (m : PhysMach) :
    (k : Nat) → k ≤ blk.instrs.val.length → SsaEnv UInt64 × PhysMach
  | 0, _ => (ssaEnv, m)
  | k + 1, hk =>
    let (sPrev, mPrev) := physMachExecPrefix blk calls stepData ssaEnv m k (Nat.le_of_succ_le hk)
    let d := stepData k (Nat.lt_of_succ_le hk)
    let isCall := calls.getD k false
    (ssaWriteMany sPrev (d.defWrites.map (fun p => (p.1, p.2.2))),
      physMachStepInstr mPrev isCall d.callClobberGpr d.callClobberFpr
        (d.defWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2))))

theorem physMachToMachEnv_execPrefix {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {t : Target} (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    (blk : ssa.SsaBlock) (calls : List Bool)
    (stepData : ∀ k (hk : k < blk.instrs.val.length), PhysInstrExecData w blk.instrs.val[k])
    (ssaEnv : SsaEnv UInt64) (m : PhysMach) (k : Nat) (hk : k ≤ blk.instrs.val.length) :
    let st := physMachExecPrefix blk calls stepData ssaEnv m k hk
    (st.1, physMachToMachEnv st.2) =
      execPrefix blk calls (fun i hi => (stepData i hi).toInstrExecData)
        ssaEnv (physMachToMachEnv m) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    simp only [physMachExecPrefix, execPrefix]
    set stP := physMachExecPrefix blk calls stepData ssaEnv m k (Nat.le_of_succ_le hk)
    set stE := execPrefix blk calls (fun i hi => (stepData i hi).toInstrExecData)
      ssaEnv (physMachToMachEnv m) k (Nat.le_of_succ_le hk)
    have hsEq : stP.1 = stE.1 := congrArg Prod.fst ih'
    have hmEq : physMachToMachEnv stP.2 = stE.2 := congrArg Prod.snd ih'
    have hstep := physMachToMachEnv_stepInstr hall stP.2 (calls.getD k false)
      (stepData k (Nat.lt_of_succ_le hk)).callClobberGpr
      (stepData k (Nat.lt_of_succ_le hk)).callClobberFpr
      (stepData k (Nat.lt_of_succ_le hk)).defWrites
      (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact (stepData k (Nat.lt_of_succ_le hk)).locEq j hj)
    refine Prod.ext ?_ ?_
    · dsimp only [PhysInstrExecData.toInstrExecData]; rw [hsEq]
    · simpa only [PhysInstrExecData.toInstrExecData, hmEq] using hstep

/-! ### Discharging `BlockDefSitesMatch` from Real Extracted `opt.cfg.def_sites` -/

/-- Monotonicity of `opt.cfg.def_sites`: length never shrinks, and any non-`.Undef`
slot either stays unchanged or transitions to `.Multi`. -/
private def DefSiteMono (d1 d2 : List opt.cfg.DefSite) : Prop :=
  ∃ hlen : d1.length ≤ d2.length,
  ∀ u (hu : u < d1.length),
    d1[u] ≠ .Undef → (d2[u]'(Nat.lt_of_lt_of_le hu hlen) = d1[u] ∨ d2[u]'(Nat.lt_of_lt_of_le hu hlen) = .Multi)

private theorem defSiteMono_refl (d : List opt.cfg.DefSite) : DefSiteMono d d :=
  ⟨Nat.le_refl _, fun _ _ _ => Or.inl rfl⟩

private theorem defSiteMono_trans {a b c : List opt.cfg.DefSite}
    (h1 : DefSiteMono a b) (h2 : DefSiteMono b c) : DefSiteMono a c := by
  obtain ⟨hl1, hm1⟩ := h1
  obtain ⟨hl2, hm2⟩ := h2
  refine ⟨Nat.le_trans hl1 hl2, fun u hu hne => ?_⟩
  rcases hm1 u hu hne with heq | hmul
  · rcases hm2 u (Nat.lt_of_lt_of_le hu hl1) (by rw [heq]; exact hne) with heq2 | hmul2
    · exact Or.inl (heq2.trans heq)
    · exact Or.inr hmul2
  · rcases hm2 u (Nat.lt_of_lt_of_le hu hl1) (by rw [hmul]; intro h; cases h) with heq2 | hmul2
    · exact Or.inr (heq2.trans hmul)
    · exact Or.inr hmul2

private theorem set_def_mono {d d' : alloc.vec.Vec opt.cfg.DefSite} {vi : ssa.ValId}
    {s : opt.cfg.DefSite} (hrun : opt.cfg.set_def d vi s = ok d') :
    DefSiteMono d.val d'.val ∧
    (∀ hv : vi.val < d.val.length,
      ∃ hlen : d.val.length ≤ d'.val.length,
      d'.val[vi.val]'(Nat.lt_of_lt_of_le hv hlen) = s ∨
      d'.val[vi.val]'(Nat.lt_of_lt_of_le hv hlen) = .Multi) := by
  unfold opt.cfg.set_def at hrun
  simp only [lift, bind_ok] at hrun
  have hcast : (UScalar.cast .Usize vi).val = vi.val := cast_usize vi
  by_cases hge : UScalar.cast .Usize vi >= alloc.vec.Vec.len d
  · rw [RegProofs.iteT hge] at hrun
    have hviGe : vi.val ≥ d.val.length := by simpa [hcast] using hge
    obtain ⟨i2, hi2, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨d1, hd1, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨⟨_, back⟩, hmut, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    cases Result.ok_injective hrun
    have hi2v : i2.val = vi.val + 1 := by
      have := add1_ok (UScalar.cast .Usize vi) i2 hi2; rwa [hcast] at this
    obtain ⟨y, hy, hyEq⟩ := (RegProofs.spec_iff_ok _ _).1
      (alloc.vec.Vec.resize_spec opt.cfg.DefSite.Insts.CoreCloneClone d i2 opt.cfg.DefSite.Undef rfl)
    rw [hy] at hd1; cases Result.ok_injective hd1
    have hd1Len : d1.val.length = i2.val := by rw [hyEq]; simp [List.resize]; omega
    have hviLtD1 : vi.val < d1.val.length := by omega
    obtain ⟨back', hmut', hmutSpec⟩ := vec_index_mut_ok' d1 (UScalar.cast .Usize vi) (by rw [hcast]; exact hviLtD1)
    rw [hmut'] at hmut; cases Result.ok_injective hmut
    have hset : (back .Multi).val = d1.val.set vi.val .Multi := by
      simpa [hcast] using hmutSpec .Multi
    have hlenLe : d.val.length ≤ (back .Multi).val.length := by rw [hset, List.length_set]; omega
    refine ⟨⟨hlenLe, fun u hu _ => ?_⟩, fun hv => absurd hv (by omega)⟩
    left
    have hne : u ≠ vi.val := by omega
    have h1 : (back .Multi).val[u]'(Nat.lt_of_lt_of_le hu hlenLe) = d1.val[u]'(by omega) := by
      simp [hset, List.getElem_set_ne hne.symm]
    rw [h1]
    have htakeLen : u < (d.val.take i2.val).length := by simp; omega
    simp [hyEq, List.resize, List.getElem_append_left htakeLen]
  · rw [RegProofs.iteF hge] at hrun
    have hv : vi.val < d.val.length := by
      have : ¬ vi.val ≥ d.val.length := by simpa [hcast] using hge
      omega
    rw [vec_index_ok' d (UScalar.cast .Usize vi) (by rw [hcast]; exact hv), bind_ok] at hrun
    have hds : d.val[(UScalar.cast .Usize vi).val]'(by rw [hcast]; exact hv) = d.val[vi.val] := by
      simp [hcast]
    rw [hds] at hrun
    cases hcur : d.val[vi.val] with
    | Undef =>
      rw [hcur] at hrun
      have heq : opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef = ok true := by
        simp [opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq]
      rw [heq, bind_ok] at hrun
      simp only [↓reduceIte] at hrun
      obtain ⟨back, hmut, hmutSpec⟩ := vec_index_mut_ok' d (UScalar.cast .Usize vi) (by rw [hcast]; exact hv)
      rw [hmut, bind_ok] at hrun
      cases Result.ok_injective hrun
      have hset : (back s).val = d.val.set vi.val s := by simpa [hcast] using hmutSpec s
      have hlenEq : (back s).val.length = d.val.length := by rw [hset, List.length_set]
      refine ⟨⟨by omega, fun u hu hne => ?_⟩, fun _ => ⟨by omega, Or.inl (by simp [hset])⟩⟩
      by_cases heqU : u = vi.val
      · subst heqU; exact absurd hcur hne
      · left; simp [hset, List.getElem_set_ne (Ne.symm heqU)]
    | Param a b =>
      rw [hcur] at hrun
      have heq : opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq (.Param a b) .Undef = ok false := by
        simp [opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq, opt.cfg.DefSite.read_discriminant]
      rw [heq, bind_ok] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨back, hmut, hmutSpec⟩ := vec_index_mut_ok' d (UScalar.cast .Usize vi) (by rw [hcast]; exact hv)
      rw [hmut, bind_ok] at hrun
      cases Result.ok_injective hrun
      have hset : (back .Multi).val = d.val.set vi.val .Multi := by simpa [hcast] using hmutSpec .Multi
      have hlenEq : (back .Multi).val.length = d.val.length := by rw [hset, List.length_set]
      refine ⟨⟨by omega, fun u hu _ => ?_⟩, fun _ => ⟨by omega, Or.inr (by simp [hset])⟩⟩
      by_cases heqU : u = vi.val
      · subst heqU; right; simp [hset]
      · left; simp [hset, List.getElem_set_ne (Ne.symm heqU)]
    | Instr a b =>
      rw [hcur] at hrun
      have heq : opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq (.Instr a b) .Undef = ok false := by
        simp [opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq, opt.cfg.DefSite.read_discriminant]
      rw [heq, bind_ok] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨back, hmut, hmutSpec⟩ := vec_index_mut_ok' d (UScalar.cast .Usize vi) (by rw [hcast]; exact hv)
      rw [hmut, bind_ok] at hrun
      cases Result.ok_injective hrun
      have hset : (back .Multi).val = d.val.set vi.val .Multi := by simpa [hcast] using hmutSpec .Multi
      have hlenEq : (back .Multi).val.length = d.val.length := by rw [hset, List.length_set]
      refine ⟨⟨by omega, fun u hu _ => ?_⟩, fun _ => ⟨by omega, Or.inr (by simp [hset])⟩⟩
      by_cases heqU : u = vi.val
      · subst heqU; right; simp [hset]
      · left; simp [hset, List.getElem_set_ne (Ne.symm heqU)]
    | Multi =>
      rw [hcur] at hrun
      have heq : opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Multi .Undef = ok false := by
        simp [opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq, opt.cfg.DefSite.read_discriminant]
      rw [heq, bind_ok] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨back, hmut, hmutSpec⟩ := vec_index_mut_ok' d (UScalar.cast .Usize vi) (by rw [hcast]; exact hv)
      rw [hmut, bind_ok] at hrun
      cases Result.ok_injective hrun
      have hset : (back .Multi).val = d.val.set vi.val .Multi := by simpa [hcast] using hmutSpec .Multi
      have hlenEq : (back .Multi).val.length = d.val.length := by rw [hset, List.length_set]
      refine ⟨⟨by omega, fun u hu _ => ?_⟩, fun _ => ⟨by omega, Or.inr (by simp [hset])⟩⟩
      by_cases heqU : u = vi.val
      · subst heqU; right; simp [hset]
      · left; simp [hset, List.getElem_set_ne (Ne.symm heqU)]

private theorem def_sites_params_spec {b : Std.Usize} {blk : ssa.SsaBlock}
    {d d' : alloc.vec.Vec opt.cfg.DefSite} {instrs : alloc.vec.Vec ssa.SsaInstr}
    (hrun : opt.cfg.def_sites_loop0_loop0 d b blk 0#usize = ok (d', instrs)) :
    instrs = blk.instrs ∧ ∃ hmono : DefSiteMono d.val d'.val,
    ∀ p (hp : p < blk.params.val.length),
      let v := (blk.params.val[p]).val
      ∀ hv : v < d.val.length,
        (∃ p32 : U32, d'.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Param (UScalar.cast .U32 b) p32) ∨
        d'.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi := by
  unfold opt.cfg.def_sites_loop0_loop0 at hrun
  refine loop_partial' _
    (fun (st : alloc.vec.Vec opt.cfg.DefSite × Std.Usize) =>
      ∃ hmono : DefSiteMono d.val st.1.val,
      ∀ p (hp : p < blk.params.val.length), p < st.2.val →
        let v := (blk.params.val[p]).val
        ∀ hv : v < d.val.length,
          (∃ p32 : U32, st.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Param (UScalar.cast .U32 b) p32) ∨
          st.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi)
    (fun (out : alloc.vec.Vec opt.cfg.DefSite × alloc.vec.Vec ssa.SsaInstr) =>
      out.2 = blk.instrs ∧ ∃ hmono : DefSiteMono d.val out.1.val,
      ∀ p (hp : p < blk.params.val.length),
        let v := (blk.params.val[p]).val
        ∀ hv : v < d.val.length,
          (∃ p32 : U32, out.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Param (UScalar.cast .U32 b) p32) ∨
          out.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi)
    ?_ _ ⟨defSiteMono_refl d.val, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ _ hrun
  rintro ⟨cur, p⟩ ⟨hmono, hprev⟩
  constructor
  · rintro ⟨outD, outI⟩ hstop
    simp only [opt.cfg.def_sites_loop0_loop0.body, lift, bind_ok] at hstop
    split at hstop
    · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      cases Result.ok_injective hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : blk.params.val.length ≤ p.val := by scalar_tac
      exact ⟨rfl, hmono, fun j hj hv => hprev j hj (by dsimp only; omega) hv⟩
  · rintro ⟨nextD, nextP⟩ hstep
    simp only [opt.cfg.def_sites_loop0_loop0.body, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      have hpLt : p.val < blk.params.val.length := by scalar_tac
      obtain ⟨vi, hvi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨d1, hd1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨p1, hp1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hviEq : vi = blk.params.val[p.val] := by
        rw [vec_index_ok' blk.params p hpLt] at hvi; cases Result.ok_injective hvi; rfl
      obtain ⟨hmono1, hself1⟩ := set_def_mono hd1
      have hp1v : nextP.val = p.val + 1 := add1_ok p nextP hp1
      refine ⟨defSiteMono_trans hmono hmono1, fun j hj hjLt hv => ?_⟩
      dsimp only at hjLt ⊢
      have hvCur : (blk.params.val[j]).val < cur.val.length := Nat.lt_of_lt_of_le hv hmono.1
      by_cases hjp : j < p.val
      · rcases hprev j hj hjp hv with ⟨p32, hEq⟩ | hMul
        · rcases hmono1.2 _ hvCur (by rw [hEq]; intro h; cases h) with hKeep | hMul'
          · exact Or.inl ⟨p32, hKeep.trans hEq⟩
          · exact Or.inr hMul'
        · rcases hmono1.2 _ hvCur (by rw [hMul]; intro h; cases h) with hKeep | hMul'
          · exact Or.inr (hKeep.trans hMul)
          · exact Or.inr hMul'
      · have hjeq : j = p.val := by omega
        subst hjeq
        obtain ⟨_, hselfEq⟩ := hself1 (by rw [hviEq]; exact hvCur)
        rcases hselfEq with hEq | hMul
        · left; refine ⟨UScalar.cast .U32 p, ?_⟩; simpa only [hviEq] using hEq
        · right; simpa only [hviEq] using hMul
    · cases Result.ok_injective hstep

private theorem def_sites_defs_loop_spec {b i : Std.Usize} {defsVec : alloc.vec.Vec ssa.ValId}
    {d d' : alloc.vec.Vec opt.cfg.DefSite}
    (hrun : opt.cfg.def_sites_loop0_loop1_loop0 d b defsVec i 0#usize = ok d') :
    ∃ hmono : DefSiteMono d.val d'.val,
    ∀ v ∈ defsVec.val.map (·.val), ∀ hv : v < d.val.length,
      d'.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Instr (UScalar.cast .U32 b) (UScalar.cast .U32 i) ∨
      d'.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi := by
  unfold opt.cfg.def_sites_loop0_loop1_loop0 at hrun
  refine loop_partial' _
    (fun (st : alloc.vec.Vec opt.cfg.DefSite × Std.Usize) =>
      ∃ hmono : DefSiteMono d.val st.1.val,
      ∀ k (hk : k < defsVec.val.length), k < st.2.val →
        let v := (defsVec.val[k]).val
        ∀ hv : v < d.val.length,
          st.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Instr (UScalar.cast .U32 b) (UScalar.cast .U32 i) ∨
          st.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi)
    (fun (out : alloc.vec.Vec opt.cfg.DefSite) => ∃ hmono : DefSiteMono d.val out.val,
      ∀ v ∈ defsVec.val.map (·.val), ∀ hv : v < d.val.length,
        out.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Instr (UScalar.cast .U32 b) (UScalar.cast .U32 i) ∨
        out.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi)
    ?_ _ ⟨defSiteMono_refl d.val, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ _ hrun
  rintro ⟨cur, k⟩ ⟨hmono, hprev⟩
  constructor
  · intro out hstop
    simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, lift, bind_ok] at hstop
    split at hstop
    · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      cases Result.ok_injective hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : defsVec.val.length ≤ k.val := by scalar_tac
      refine ⟨hmono, fun v hvMem hv => ?_⟩
      obtain ⟨vi, hviMem, rfl⟩ := List.mem_map.mp hvMem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hviMem
      exact hprev j hj (by dsimp only; omega) hv
  · rintro ⟨nextD, nextK⟩ hstep
    simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      have hkLt : k.val < defsVec.val.length := by scalar_tac
      obtain ⟨vi, hvi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨d1, hd1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨k1, hk1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hviEq : vi = defsVec.val[k.val] := by
        rw [vec_index_ok' defsVec k hkLt] at hvi; cases Result.ok_injective hvi; rfl
      obtain ⟨hmono1, hself1⟩ := set_def_mono hd1
      have hk1v : nextK.val = k.val + 1 := add1_ok k nextK hk1
      refine ⟨defSiteMono_trans hmono hmono1, fun j hj hjLt hv => ?_⟩
      dsimp only at hjLt ⊢
      have hvCur : (defsVec.val[j]).val < cur.val.length := Nat.lt_of_lt_of_le hv hmono.1
      by_cases hjk : j < k.val
      · rcases hprev j hj hjk hv with hEq | hMul
        · rcases hmono1.2 _ hvCur (by rw [hEq]; intro h; cases h) with hKeep | hMul'
          · exact Or.inl (hKeep.trans hEq)
          · exact Or.inr hMul'
        · rcases hmono1.2 _ hvCur (by rw [hMul]; intro h; cases h) with hKeep | hMul'
          · exact Or.inr (hKeep.trans hMul)
          · exact Or.inr hMul'
      · have hjeq : j = k.val := by omega
        subst hjeq
        obtain ⟨_, hselfEq⟩ := hself1 (by rw [hviEq]; exact hvCur)
        simpa only [hviEq] using hselfEq
    · cases Result.ok_injective hstep

private theorem def_sites_instrs_spec {b : Std.Usize} {v : alloc.vec.Vec ssa.SsaInstr}
    {d d' : alloc.vec.Vec opt.cfg.DefSite} {defs0 defs' : alloc.vec.Vec ssa.ValId}
    (hrun : opt.cfg.def_sites_loop0_loop1 d b defs0 v 0#usize = ok (d', defs')) :
    ∃ hmono : DefSiteMono d.val d'.val,
    ∀ k (hk : k < v.val.length), ∀ u ∈ defsOf v.val[k], ∀ hu : u < d.val.length,
      (∃ i32 : U32, d'.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Instr (UScalar.cast .U32 b) i32) ∨
      d'.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Multi := by
  unfold opt.cfg.def_sites_loop0_loop1 at hrun
  refine loop_partial' _
    (fun (st : alloc.vec.Vec opt.cfg.DefSite × alloc.vec.Vec ssa.ValId × Std.Usize) =>
      ∃ hmono : DefSiteMono d.val st.1.val,
      ∀ k (hk : k < v.val.length), k < st.2.2.val → ∀ u ∈ defsOf v.val[k],
        ∀ hu : u < d.val.length,
          (∃ i32 : U32, st.1.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Instr (UScalar.cast .U32 b) i32) ∨
          st.1.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Multi)
    (fun (out : alloc.vec.Vec opt.cfg.DefSite × alloc.vec.Vec ssa.ValId) =>
      ∃ hmono : DefSiteMono d.val out.1.val,
      ∀ k (hk : k < v.val.length), ∀ u ∈ defsOf v.val[k], ∀ hu : u < d.val.length,
        (∃ i32 : U32, out.1.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Instr (UScalar.cast .U32 b) i32) ∨
        out.1.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Multi)
    ?_ _ ⟨defSiteMono_refl d.val, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ _ hrun
  rintro ⟨cur, curDefs, i⟩ ⟨hmono, hprev⟩
  constructor
  · rintro ⟨outD, outDefs⟩ hstop
    simp only [opt.cfg.def_sites_loop0_loop1.body] at hstop
    split at hstop
    · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      cases Result.ok_injective hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : v.val.length ≤ i.val := by scalar_tac
      exact ⟨hmono, fun k hk u huMem hu => hprev k hk (by dsimp only; omega) u huMem hu⟩
  · rintro ⟨nextD, nextDefs, nextI⟩ hstep
    simp only [opt.cfg.def_sites_loop0_loop1.body] at hstep
    split at hstep
    · rename_i hlt
      have hiLt : i.val < v.val.length := by scalar_tac
      obtain ⟨defs1, hresz, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨si, hsi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨defs2, hdefs2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨d1, hd1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨i2, hi2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hdefs1Empty : defs1 = alloc.vec.Vec.new ssa.ValId := by
        obtain ⟨y, hy, hyEq⟩ := (RegProofs.spec_iff_ok _ _).1
          (alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone curDefs 0#usize 0#u32 rfl)
        rw [hy] at hresz; cases Result.ok_injective hresz
        have hnil : defs1.val = [] := by rw [hyEq]; simp [List.resize]
        rcases defs1 with ⟨⟨l, list, bound⟩⟩
        cases list with
        | nil => rfl
        | cons _ _ => cases hnil
      have hsiEq : si = v.val[i.val] := by
        rw [vec_index_ok' v i hiLt] at hsi; cases Result.ok_injective hsi; rfl
      rw [hdefs1Empty, hsiEq] at hdefs2
      have hdefsEq : nextDefs.val.map (·.val) = defsOf v.val[i.val] := by
        rw [defsOf_eq hdefs2]; rfl
      obtain ⟨hmono1, hdefsLoop⟩ := def_sites_defs_loop_spec hd1
      have hi2v : nextI.val = i.val + 1 := add1_ok i nextI hi2
      refine ⟨defSiteMono_trans hmono hmono1, fun k hk hkLt u huMem hu => ?_⟩
      dsimp only at hkLt ⊢
      have huCur : u < cur.val.length := Nat.lt_of_lt_of_le hu hmono.1
      by_cases hki : k < i.val
      · rcases hprev k hk hki u huMem hu with ⟨i32, hEq⟩ | hMul
        · rcases hmono1.2 _ huCur (by rw [hEq]; intro h; cases h) with hKeep | hMul'
          · exact Or.inl ⟨i32, hKeep.trans hEq⟩
          · exact Or.inr hMul'
        · rcases hmono1.2 _ huCur (by rw [hMul]; intro h; cases h) with hKeep | hMul'
          · exact Or.inr (hKeep.trans hMul)
          · exact Or.inr hMul'
      · have hkeq : k = i.val := by omega
        subst hkeq
        rw [← hdefsEq] at huMem
        rcases hdefsLoop u huMem huCur with hEq | hMul
        · exact Or.inl ⟨UScalar.cast .U32 i, hEq⟩
        · exact Or.inr hMul
    · cases Result.ok_injective hstep

/-- **Extracted `opt.cfg.def_sites` Soundness (Discharging `BlockDefSitesMatch`).**
Directly on the real Aeneas-extracted `opt.cfg.def_sites f = ok defs`: when `f` satisfies
SSA single-definition well-formedness (`∀ v < defs.val.length, defs.val[v] ≠ .Multi`),
`f.blocks.val.length ≤ U32.max + 1`, and all value IDs defined in block `b` are in range
`< f.val_types.val.length`, `BlockDefSitesMatch f.val_types.val.length defs.val b f.blocks.val[b]`
holds! -/
theorem def_sites_matches_block {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (hdefs : opt.cfg.def_sites f = ok defs)
    (hNoMulti : ∀ v (hv : v < defs.val.length), defs.val[v] ≠ .Multi)
    (hbMax : f.blocks.val.length ≤ U32.max + 1) :
    f.val_types.val.length ≤ defs.val.length ∧
    ∀ b (hb : b < f.blocks.val.length),
      (∀ p ∈ (f.blocks.val[b]).params.val, p.val < f.val_types.val.length) →
      (∀ k (hk : k < (f.blocks.val[b]).instrs.val.length),
        ∀ d ∈ defsOf (f.blocks.val[b]).instrs.val[k], d < f.val_types.val.length) →
      BlockDefSitesMatch f.val_types.val.length defs.val b (f.blocks.val[b]) := by
  unfold opt.cfg.def_sites at hdefs
  obtain ⟨d0, hd0, hdefs⟩ := (bind_eq_ok _ _ _).mp hdefs
  have hd0Len : d0.val.length = f.val_types.val.length := by
    obtain ⟨y, hy, hyEq⟩ := (RegProofs.spec_iff_ok _ _).1
      (alloc.vec.Vec.resize_spec opt.cfg.DefSite.Insts.CoreCloneClone
        (alloc.vec.Vec.new opt.cfg.DefSite) (alloc.vec.Vec.len f.val_types) opt.cfg.DefSite.Undef rfl)
    rw [hy] at hd0; cases Result.ok_injective hd0; simp [hyEq, List.resize]
  unfold opt.cfg.def_sites_loop0 at hdefs
  have hloop :
      ∃ hmono : DefSiteMono d0.val defs.val,
      ∀ b (hb : b < f.blocks.val.length),
        (∀ k (hk : k < (f.blocks.val[b]).params.val.length),
          let v := ((f.blocks.val[b]).params.val[k]).val
          ∀ hv : v < d0.val.length,
            (∃ p32, defs.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Param (UScalar.ofNatCore b (by scalar_tac)) p32) ∨
            defs.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi) ∧
        (∀ k (hk : k < (f.blocks.val[b]).instrs.val.length),
          ∀ u ∈ defsOf (f.blocks.val[b]).instrs.val[k],
            ∀ hu : u < d0.val.length,
              (∃ i32, defs.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Instr (UScalar.ofNatCore b (by scalar_tac)) i32) ∨
              defs.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Multi) := by
    refine loop_partial' _
      (fun (st : alloc.vec.Vec opt.cfg.DefSite × Std.Usize × alloc.vec.Vec ssa.ValId) =>
        ∃ hmono : DefSiteMono d0.val st.1.val,
        ∀ b (hb : b < f.blocks.val.length), b < st.2.1.val →
          (∀ k (hk : k < (f.blocks.val[b]).params.val.length),
            let v := ((f.blocks.val[b]).params.val[k]).val
            ∀ hv : v < d0.val.length,
              (∃ p32, st.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Param (UScalar.ofNatCore b (by scalar_tac)) p32) ∨
              st.1.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi) ∧
          (∀ k (hk : k < (f.blocks.val[b]).instrs.val.length),
            ∀ u ∈ defsOf (f.blocks.val[b]).instrs.val[k],
              ∀ hu : u < d0.val.length,
                (∃ i32, st.1.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Instr (UScalar.ofNatCore b (by scalar_tac)) i32) ∨
                st.1.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Multi))
      (fun (out : alloc.vec.Vec opt.cfg.DefSite) =>
        ∃ hmono : DefSiteMono d0.val out.val,
        ∀ b (hb : b < f.blocks.val.length),
          (∀ k (hk : k < (f.blocks.val[b]).params.val.length),
            let v := ((f.blocks.val[b]).params.val[k]).val
            ∀ hv : v < d0.val.length,
              (∃ p32, out.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Param (UScalar.ofNatCore b (by scalar_tac)) p32) ∨
              out.val[v]'(Nat.lt_of_lt_of_le hv hmono.1) = .Multi) ∧
          (∀ k (hk : k < (f.blocks.val[b]).instrs.val.length),
            ∀ u ∈ defsOf (f.blocks.val[b]).instrs.val[k],
              ∀ hu : u < d0.val.length,
                (∃ i32, out.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Instr (UScalar.ofNatCore b (by scalar_tac)) i32) ∨
                out.val[u]'(Nat.lt_of_lt_of_le hu hmono.1) = .Multi))
      ?_ _ ⟨defSiteMono_refl d0.val, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ _ hdefs
    rintro ⟨cur, b, curDefs⟩ ⟨hmono, hprev⟩
    constructor
    · intro out hstop
      simp only [opt.cfg.def_sites_loop0.body] at hstop
      split at hstop
      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
        obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
        obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
        obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
        cases Result.ok_injective hstop
      · rename_i hge
        cases Result.ok_injective hstop
        have hlen : f.blocks.val.length ≤ b.val := by scalar_tac
        exact ⟨hmono, fun j hj => hprev j hj (by dsimp only; omega)⟩
    · rintro ⟨nextD, nextB, nextDefs⟩ hstep
      simp only [opt.cfg.def_sites_loop0.body] at hstep
      split at hstep
      · rename_i hlt
        have hbLt : b.val < f.blocks.val.length := by scalar_tac
        obtain ⟨blk, hblk, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨⟨d1, v1⟩, hparams, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨⟨d2, defs1⟩, hinstrs, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨b1, hb1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        have hblkEq : blk = f.blocks.val[b.val] := by
          rw [vec_index_ok' f.blocks b hbLt] at hblk; cases Result.ok_injective hblk; rfl
        subst hblkEq
        obtain ⟨hv1Eq, hmono1, hparamSites⟩ := def_sites_params_spec hparams
        subst hv1Eq
        obtain ⟨hmono2, hinstrSites⟩ := def_sites_instrs_spec hinstrs
        have hmono12 := defSiteMono_trans hmono1 hmono2
        have hb1v : nextB.val = b.val + 1 := add1_ok b nextB hb1
        have hbCast : UScalar.cast .U32 b = UScalar.ofNatCore b.val (by scalar_tac) := by
          apply UScalar.eq_of_val_eq
          scalar_tac
        refine ⟨defSiteMono_trans hmono hmono12, fun j hj hjLt => ?_⟩
        dsimp only at hjLt ⊢
        by_cases hjb : j < b.val
        · obtain ⟨hpPrev, hiPrev⟩ := hprev j hj hjb
          refine ⟨fun k hk hv => ?_, fun k hk u huMem hu => ?_⟩
          · have hvCur : ((f.blocks.val[j]).params.val[k]).val < cur.val.length := Nat.lt_of_lt_of_le hv hmono.1
            rcases hpPrev k hk hv with ⟨p32, hEq⟩ | hMul
            · rcases hmono12.2 _ hvCur (by rw [hEq]; intro h; cases h) with hKeep | hMul'
              · exact Or.inl ⟨p32, hKeep.trans hEq⟩
              · exact Or.inr hMul'
            · rcases hmono12.2 _ hvCur (by rw [hMul]; intro h; cases h) with hKeep | hMul'
              · exact Or.inr (hKeep.trans hMul)
              · exact Or.inr hMul'
          · have huCur : u < cur.val.length := Nat.lt_of_lt_of_le hu hmono.1
            rcases hiPrev k hk u huMem hu with ⟨i32, hEq⟩ | hMul
            · rcases hmono12.2 _ huCur (by rw [hEq]; intro h; cases h) with hKeep | hMul'
              · exact Or.inl ⟨i32, hKeep.trans hEq⟩
              · exact Or.inr hMul'
            · rcases hmono12.2 _ huCur (by rw [hMul]; intro h; cases h) with hKeep | hMul'
              · exact Or.inr (hKeep.trans hMul)
              · exact Or.inr hMul'
        · have hjeq : j = b.val := by omega
          subst hjeq
          refine ⟨fun k hk hv => ?_, fun k hk u huMem hu => ?_⟩
          · have hvCur : ((f.blocks.val[b.val]).params.val[k]).val < cur.val.length := Nat.lt_of_lt_of_le hv hmono.1
            have hvD1 : ((f.blocks.val[b.val]).params.val[k]).val < d1.val.length := Nat.lt_of_lt_of_le hvCur hmono1.1
            rcases hparamSites k hk hvCur with ⟨p32, hEq⟩ | hMul
            · rcases hmono2.2 _ hvD1 (by rw [hEq]; intro h; cases h) with hKeep | hMul'
              · left; refine ⟨p32, ?_⟩; rw [← hbCast]; exact hKeep.trans hEq
              · exact Or.inr hMul'
            · rcases hmono2.2 _ hvD1 (by rw [hMul]; intro h; cases h) with hKeep | hMul'
              · exact Or.inr (hKeep.trans hMul)
              · exact Or.inr hMul'
          · have huD1 : u < d1.val.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu hmono.1) hmono1.1
            rcases hinstrSites k hk u huMem huD1 with ⟨i32, hEq⟩ | hMul
            · left; refine ⟨i32, ?_⟩; rw [← hbCast]; exact hEq
            · exact Or.inr hMul
      · cases Result.ok_injective hstep
  obtain ⟨hmonoAll, hsites⟩ := hloop
  have hlenLe : f.val_types.val.length ≤ defs.val.length := hd0Len ▸ hmonoAll.1
  refine ⟨hlenLe, fun b hb hParamsIn hDefsIn => ?_⟩
  obtain ⟨hpB, hiB⟩ := hsites b hb
  refine ⟨fun p hpMem => ?_, fun k hk d hdMem => ?_⟩
  · have hpLt : p.val < f.val_types.val.length := hParamsIn p hpMem
    have hpD0 : p.val < d0.val.length := hd0Len.symm ▸ hpLt
    have hpDef : p.val < defs.val.length := Nat.lt_of_lt_of_le hpLt hlenLe
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpMem
    rcases hpB k hk hpD0 with ⟨p32, hEq⟩ | hMul
    · exact ⟨hpLt, hpDef, by simp [hEq, defBlock]⟩
    · exact absurd hMul (hNoMulti _ hpDef)
  · have hdLt : d < f.val_types.val.length := hDefsIn k hk d hdMem
    have hdD0 : d < d0.val.length := hd0Len.symm ▸ hdLt
    have hdDef : d < defs.val.length := Nat.lt_of_lt_of_le hdLt hlenLe
    rcases hiB k hk d hdMem hdD0 with ⟨i32, hEq⟩ | hMul
    · exact ⟨hdLt, hdDef, by simp [hEq, defBlock]⟩
    · exact absurd hMul (hNoMulti _ hdDef)

/-- Direct `Spec.Mach.PhysMach` block-execution soundness predicate for one CFG block:
given initial `PhysMachAgreement` on `live_in[bIdx]` and valid param writes, executing
`physMachExecPrefix` directly on `PhysMach` guarantees every instruction operand read,
every instruction `sideOf` side-exit, every terminator operand read, and **every normal
CFG successor ends in `PhysMachAgreement`** on `live_in[s]`. -/
def PhysMachBlockSound (vt : List ssa.ValType) (w : witness.FuncRegAllocWitness)
    (blk : ssa.SsaBlock) (callsBlk : List Bool)
    (live_in : Slice opt.util.BitSet) (bIdx : Nat) (hbIn : bIdx < live_in.val.length)
    (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId) : Prop :=
  ∀ (paramWrites : List (Nat × witness.PhysLoc × UInt64))
    (hPLen : paramWrites.length = blk.params.val.length),
    (∀ k (hk : k < paramWrites.length),
      paramWrites[k].1 = (blk.params.val[k]'(hPLen ▸ hk)).val) →
    (∀ k (hk : k < paramWrites.length),
      witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) →
    ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), PhysInstrExecData w blk.instrs.val[k])
    (ssaEnv : SsaEnv UInt64) (m : PhysMach),
    PhysMachAgreement w (bmem live_in.val[bIdx]) ssaEnv m →
    let ssa0 := ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
    let m0 := physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))
    let stEnd := physMachExecPrefix blk callsBlk stepData ssa0 m0 blk.instrs.val.length le_rfl
    (∀ k (hk : k < blk.instrs.val.length),
      let st := physMachExecPrefix blk callsBlk stepData ssa0 m0 k (Nat.le_of_lt hk)
      (∀ u ∈ usesOf blk.instrs.val[k],
        ∃ l, witnessLoc w u = some l ∧ some (st.2.read (physLocToMachLoc l)) = st.1 u) ∧
      (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
        let stNext := physMachExecPrefix blk callsBlk stepData ssa0 m0 (k + 1) hk
        ∀ x, x < vt.length → bmem live_in.val[tgt.val] x = true →
          x ∉ defsOf blk.instrs.val[k] →
          ∃ l, witnessLoc w x = some l ∧ some (stNext.2.read (physLocToMachLoc l)) = st.1 x)) ∧
    (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ some (stEnd.2.read (physLocToMachLoc l)) = stEnd.1 u) ∧
    (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
      PhysMachAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2)

private theorem physMach_lift_cfg_block
    {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    {blk : ssa.SsaBlock} {callsBlk : List Bool}
    {live_in : Slice opt.util.BitSet} {bIdx : Nat} (hbIn : bIdx < live_in.val.length)
    {succ : alloc.vec.Vec ssa.BlockId} {tu : alloc.vec.Vec ssa.ValId}
    (hcfg :
      ∀ (paramWrites : List (Nat × witness.PhysLoc × UInt64))
        (hPLen : paramWrites.length = blk.params.val.length),
        (∀ k (hk : k < paramWrites.length),
          paramWrites[k].1 = (blk.params.val[k]'(hPLen ▸ hk)).val) →
        (∀ k (hk : k < paramWrites.length),
          witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) →
        ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData UInt64 w blk.instrs.val[k])
        (ssaEnv : SsaEnv UInt64) (machEnv : MachEnv UInt64),
        EnvAgreement w (bmem live_in.val[bIdx]) ssaEnv machEnv →
        let ssa0 := ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
        let m0 := machEnv.writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))
        let stEnd := execPrefix blk callsBlk stepData ssa0 m0 blk.instrs.val.length le_rfl
        (∀ k (hk : k < blk.instrs.val.length),
          let st := execPrefix blk callsBlk stepData ssa0 m0 k (Nat.le_of_lt hk)
          (∀ u ∈ usesOf blk.instrs.val[k],
            ∃ l, witnessLoc w u = some l ∧ st.2.read l = st.1 u) ∧
          (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
            let stNext := execPrefix blk callsBlk stepData ssa0 m0 (k + 1) hk
            ∀ x, x < vt.length → bmem live_in.val[tgt.val] x = true →
              x ∉ defsOf blk.instrs.val[k] →
              ∃ l, witnessLoc w x = some l ∧ stNext.2.read l = st.1 x)) ∧
        (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ stEnd.2.read l = stEnd.1 u) ∧
        (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
          EnvAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2)) :
    PhysMachBlockSound vt w blk callsBlk live_in bIdx hbIn succ tu := by
  intro paramWrites hPLen hPId hPLoc stepData ssaEnv m hagPhys
  have hagEnv : EnvAgreement w (bmem live_in.val[bIdx]) ssaEnv (physMachToMachEnv m) :=
    (physMachAgreement_iff_envAgreement hall).mp hagPhys
  have hm0 : physMachToMachEnv
      (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) =
      (physMachToMachEnv m).writeMany (paramWrites.map (fun p => (p.2.1, p.2.2))) := by
    refine physMachToMachEnv_writeMany hall m paramWrites (fun p hp => ?_)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact hPLoc k hk
  have hcfg' := hcfg paramWrites hPLen hPId hPLoc
    (fun i hi => (stepData i hi).toInstrExecData) ssaEnv (physMachToMachEnv m) hagEnv
  have hprefEq : ∀ k (hk : k ≤ blk.instrs.val.length),
      let stP := physMachExecPrefix blk callsBlk stepData
        (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
        (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) k hk
      let stE := execPrefix blk callsBlk
        (fun i hi => (stepData i hi).toInstrExecData)
        (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
        ((physMachToMachEnv m).writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))) k hk
      stP.1 = stE.1 ∧ physMachToMachEnv stP.2 = stE.2 := by
    intro k hk
    have h := physMachToMachEnv_execPrefix hall blk callsBlk stepData
      (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
      (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) k hk
    rw [hm0] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨hInstrs, hTerm, hSuccs⟩ := hcfg'
  refine ⟨fun k hk => ?_, fun u hu => ?_, fun s hsMem hs => ?_⟩
  · obtain ⟨hUses, hSide⟩ := hInstrs k hk
    obtain ⟨h1, h2⟩ := hprefEq k (Nat.le_of_lt hk)
    obtain ⟨_, h2Next⟩ := hprefEq (k + 1) hk
    refine ⟨fun u hu => ?_, fun tgt htgt htgtLt x hxLt hxLive hxNotDef => ?_⟩
    · obtain ⟨l, hl, hread⟩ := hUses u hu
      have hok := (witnessLoc_machLocOK hall hl).2
      refine ⟨l, hl, ?_⟩
      rw [← physMachToMachEnv_read _ hok, h2, h1]; exact hread
    · obtain ⟨l, hl, hread⟩ := hSide tgt htgt htgtLt x hxLt hxLive hxNotDef
      have hok := (witnessLoc_machLocOK hall hl).2
      refine ⟨l, hl, ?_⟩
      rw [← physMachToMachEnv_read _ hok, h2Next, h1]; exact hread
  · obtain ⟨l, hl, hread⟩ := hTerm u hu
    obtain ⟨h1, h2⟩ := hprefEq blk.instrs.val.length le_rfl
    have hok := (witnessLoc_machLocOK hall hl).2
    refine ⟨l, hl, ?_⟩
    rw [← physMachToMachEnv_read _ hok, h2, h1]; exact hread
  · obtain ⟨h1, h2⟩ := hprefEq blk.instrs.val.length le_rfl
    have hagE := hSuccs s hsMem hs
    rw [← h1, ← h2] at hagE
    exact (physMachAgreement_iff_envAgreement hall).mpr hagE

private theorem regcheck_mach_prep
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness} {t : Target}
    {nv : Usize} {loc : alloc.vec.Vec U32} {is_spill : alloc.vec.Vec Bool}
    (hnv : nv.val = f.val_types.val.length)
    (hll : f.val_types.val.length ≤ U32.max)
    (hassign : opt.regcheck.check_assignments_mach (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK)
    (htables : opt.regcheck.build_loc_tables nv w = ok (loc, is_spill)) :
    (∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k) ∧
    loc.deref.val.length ≤ U32.max ∧
    LocTableAgrees w loc.deref.val is_spill.deref.val := by
  have hall : ∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k := by
    have hspec := check_assignments_mach_spec (alloc.vec.Vec.deref f.val_types) w t
    rw [hassign] at hspec
    simpa only [deref_val] using (Aeneas.Std.WP.spec_ok _).mp hspec rfl
  obtain ⟨loc', is_spill', htabRun, hlenL, _, htab⟩ := build_loc_tables_spec hall hnv
  have hpair := Prod.mk.inj (Result.ok_injective (htabRun.symm.trans htables))
  have hlenL' : loc.val.length = nv.val := hpair.1 ▸ hlenL
  have htab0 : LocTableAgrees w loc.val is_spill.val := hpair.1 ▸ hpair.2 ▸ htab
  refine ⟨hall, by simpa [deref_val, hlenL', hnv] using hll, by simpa [deref_val] using htab0⟩

/-- **Flagship Phase 3 Front A-3 End-to-End `Spec.Mach.PhysMach` Full-CFG Soundness Theorem.**
Directly connects ALL 6 real Aeneas-extracted Rust functions (`opt.regcheck.check_assignments_mach`
allowing `F64`-in-GPR, `opt.regcheck.build_loc_tables`, `opt.cfg.def_sites`,
`opt.regcheck.missing_location`, `opt.regcheck.liveness_is_postfix`, and
`opt.regcheck.check_interference`) with **ZERO `LocTableAgrees`** and **ZERO `BlockDefSitesMatch`**
external hypotheses:
- Executes directly on `Spec.Mach.PhysMach` via `physMachExecPrefix`;
- Proves every block param and instruction def in every reachable block has a `witnessLoc`
  (discharging `hPLoc` / `locEq`);
- Proves every instruction operand read, every instruction `sideOf` side-exit, every terminator
  operand read, and **every normal CFG successor ends directly in `PhysMachAgreement`**
  (supporting multi-block CFG induction on real `PhysMach`)! -/
theorem physMach_regcheck_cfg_sound_mach
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness} {t : Target}
    {nv nlocs : Usize} {loc : alloc.vec.Vec U32} {is_spill : alloc.vec.Vec Bool}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {rpo_index : Slice U32}
    {live_in : Slice opt.util.BitSet} {rpo : Slice U32}
    {calls : Slice (alloc.vec.Vec Bool)}
    (hnv : nv.val = f.val_types.val.length)
    (hll : f.val_types.val.length ≤ U32.max)
    (hbMax : f.blocks.val.length ≤ U32.max + 1)
    (hassign : opt.regcheck.check_assignments_mach (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK)
    (htables : opt.regcheck.build_loc_tables nv w = ok (loc, is_spill))
    (hdefs : opt.cfg.def_sites f = ok defs)
    (hNoMulti : ∀ v (hv : v < defs.val.length), defs.val[v] ≠ .Multi)
    (hmiss : opt.regcheck.missing_location nv defs.deref rpo_index loc.deref = ok false)
    (hpost : opt.regcheck.liveness_is_postfix f live_in rpo = ok true)
    (hinterf : opt.regcheck.check_interference f nlocs loc.deref is_spill.deref live_in rpo calls = ok 0#u8)
    {r : Nat} (hr : r < rpo.val.length)
    (hrpoLen : rpo.val[r].val < rpo_index.val.length)
    (hrpoReach : rpo_index.val[rpo.val[r].val] ≠ opt.cfg.NONE)
    (hParamsIn : ∀ hb : rpo.val[r].val < f.blocks.val.length,
      ∀ p ∈ (f.blocks.val[rpo.val[r].val]).params.val, p.val < f.val_types.val.length)
    (hDefsIn : ∀ hb : rpo.val[r].val < f.blocks.val.length,
      ∀ k (hk : k < (f.blocks.val[rpo.val[r].val]).instrs.val.length),
        ∀ d ∈ defsOf (f.blocks.val[rpo.val[r].val]).instrs.val[k], d < f.val_types.val.length) :
    ∃ (hb : rpo.val[r].val < f.blocks.val.length)
      (hc : rpo.val[r].val < calls.val.length)
      (hbIn : rpo.val[r].val < live_in.val.length)
      (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId),
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      ((∀ p ∈ blk.params.val, ∃ l, witnessLoc w p.val = some l) ∧
       (∀ k (hk : k < blk.instrs.val.length), ∀ d ∈ defsOf blk.instrs.val[k],
          ∃ l, witnessLoc w d = some l)) ∧
      PhysMachBlockSound f.val_types.val w blk (calls.val[rpo.val[r].val]).val
        live_in rpo.val[r].val hbIn succ tu := by
  obtain ⟨hall, hll', htab'⟩ := regcheck_mach_prep hnv hll hassign htables
  obtain ⟨_, hdefMatch⟩ := def_sites_matches_block hdefs hNoMulti hbMax
  obtain ⟨hb, hc, hbIn, succ, tu, hsucc, htu, hcfg⟩ :=
    regcheck_cfg_sound_of_tab (Val := UInt64) (fun _ _ hl => (witnessLoc_machLocOK hall hl).1)
      htab' hpost hll' (Nat.le_succ_of_le hll) hinterf hr
  have hblockDef : BlockDefSitesMatch nv.val defs.deref.val (rpo.val[r].val) (f.blocks.val[rpo.val[r].val]) := by
    rw [hnv, deref_val]
    exact hdefMatch (rpo.val[r].val) hb (hParamsIn hb) (hDefsIn hb)
  have hresDefs := missing_location_resolves_block_defs htab' hmiss hrpoLen hrpoReach hblockDef
  exact ⟨hb, hc, hbIn, succ, tu, hsucc, htu, hresDefs,
    physMach_lift_cfg_block hall hbIn hcfg⟩

end BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
