/-
  `Spec.Mach.PhysMach` homomorphism, constructive `buildLocTables` (eliminating
  `LocTableAgrees`), production `mach::validate_regalloc_w` (`MachLocOK` with
  GPR-resident `F64`), `missing_location`-discharged full-CFG soundness (normal
  edges + `sideOf` side-exits), and 4-region `MachFrameLayout` disjointness
  (`SpillSlot` vs `SaveArea` vs `StackAlloc` vs `BsMatchState`) — Phase 3 Front A-2.

  All theorems are universal across all functions (0 toy 1-fn witnesses, 0 `cbv`,
  0 `*Cbv` transitive imports).
-/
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

end BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
