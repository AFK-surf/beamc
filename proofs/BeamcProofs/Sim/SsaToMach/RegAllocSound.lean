/-
  Full-function `RegCheck` physical-location non-interference soundness and
  `CoreSSA → MachEnv` semantic bridge (Phase 3 Front A).

  Connects all four Aeneas-extracted `opt.regcheck` verification stages directly
  to a physical machine environment (`MachEnv`: GPRs `0..31`, FPRs `32..63`, and
  8-byte aligned stack `SpillSlot`s) with **zero `cbv`** and **zero `*Cbv`**
  dependencies:

  1. `opt.regcheck.check_assignments` (`RegProofs.check_assignments_spec`) →
     strict injectivity of `loc_index` on accepted `PhysLoc`s, 8-byte
     non-overlapping spill slots, and a concrete `Sim.SsaToMach.LocationView`;
  2. `opt.regcheck.check_interference` (`InterfProofs.check_interference_sound`) →
     per-instruction atomic read-before-write `EnvAgreement` preservation across
     normal instructions, full GPR/FPR-clobbering call-like instructions
     (`is_call_like_w`), side exits, and parallel block-parameter writes;
  3. `opt.regcheck.liveness_is_postfix` (`LivenessProofs.liveness_is_postfix_sound`)
     + `opt.regcheck.block_live_in` (`block_live_in_covers_walk`) →
     inter-block CFG closure from `live_in[b]` through block entry, all
     instructions `0..blk.instrs.length`, terminator operand reads, and into
     `live_in[succ]` for every successor `succ`.
-/
import BeamcProofs.Opt.RegCheckSound
import BeamcProofs.Opt.RegCheckInterf
import BeamcProofs.Opt.RegCheckLiveness
import BeamcProofs.Sim.SsaToMach.RegCheck

namespace BeamcProofs.Sim.SsaToMach.RegAllocSound

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.RegProofs
open BeamcCore.Opt.InterfProofs
open BeamcCore.Opt.LivenessProofs
open BeamcProofs.Spec.Mach (Loc)

/-! ## Section 1: `PhysLoc` ↔ Dense `loc_index` Injectivity & `LocationView` Bridge -/

/-- Exact `Nat` mirror of `opt::regcheck::loc_index`:
`Reg r ↦ r.val` (`< 64`), `SpillSlot off ↦ 64 + off.val.toNat / 8` (`≥ 64`). -/
def locIndexNat : witness.PhysLoc → Nat
  | .Reg r => r.val
  | .SpillSlot off => 64 + off.val.toNat / 8

/-- Whether a physical location is a stack spill slot (survives call clobbers). -/
def isSpillLoc : witness.PhysLoc → Bool
  | .Reg _ => false
  | .SpillSlot _ => true

/-- Decode a dense `regcheck` location index into `Spec.Mach.Loc`
(with `Loc.slot` in exact frame byte offsets `8 * (i - 64)`). -/
def decodeLocIndex (i : Nat) : Loc :=
  if i < 32 then .gpr i else if i < 64 then .fpr (i - 32) else .slot (8 * (i - 64))

/-- Map a `PhysLoc` directly into `Spec.Mach.Loc`
(`GPR 0..31`, `FPR 0..31`, and `SpillSlot` byte offset `off.val.toNat`). -/
def physLocToMachLoc : witness.PhysLoc → Loc
  | .Reg r => if r.val < 32 then .gpr r.val else .fpr (r.val - 32)
  | .SpillSlot off => .slot off.val.toNat

theorem decodeLocIndex_injective : ∀ i j, decodeLocIndex i = decodeLocIndex j → i = j := by
  intro i j h
  unfold decodeLocIndex at h
  by_cases hi1 : i < 32 <;> by_cases hi2 : i < 64 <;>
    by_cases hj1 : j < 32 <;> by_cases hj2 : j < 64 <;>
    simp [hi1, hi2, hj1, hj2] at h <;> omega

theorem locOK_reg_lt_64 {t : Target} {fp : Bool} {fs : U32} {r : U8}
    (h : LocOK t fp fs (.Reg r)) : r.val < 64 := by
  simp only [LocOK] at h
  cases t <;> cases fp <;> simp [allowed] at h <;> omega

theorem locIndexNat_lt_64_of_reg {t : Target} {fp : Bool} {fs : U32} {r : U8}
    (h : LocOK t fp fs (.Reg r)) : locIndexNat (.Reg r) < 64 :=
  locOK_reg_lt_64 h

theorem locIndexNat_ge_64_of_spill (off : I32) : 64 ≤ locIndexNat (.SpillSlot off) :=
  Nat.le_add_right 64 _

theorem decodeLocIndex_locIndexNat {t : Target} {fp : Bool} {fs : U32} {l : witness.PhysLoc}
    (h : LocOK t fp fs l) :
    decodeLocIndex (locIndexNat l) = physLocToMachLoc l := by
  cases l with
  | Reg r =>
    have hlt := locOK_reg_lt_64 h
    by_cases hr : r.val < 32 <;> simp [decodeLocIndex, locIndexNat, physLocToMachLoc, hlt, hr]
  | SpillSlot off =>
    simp only [LocOK] at h
    have hmul : 8 * (off.val.toNat / 8) = off.val.toNat := by omega
    simp [decodeLocIndex, locIndexNat, physLocToMachLoc, hmul,
      show ¬ (64 + off.val.toNat / 8 < 32) by omega,
      show ¬ (64 + off.val.toNat / 8 < 64) by omega]

/-- **Strict injectivity of `loc_index` on accepted `PhysLoc`s.**
GPRs (`< 32`), FPRs (`32..63`), and 8-aligned in-frame `SpillSlot`s (`64 + off/8`)
never alias in `regcheck`'s dense location table. -/
theorem locIndexNat_injective_on_locOK {t : Target} {fp1 fp2 : Bool} {fs : U32}
    {l1 l2 : witness.PhysLoc}
    (h1 : LocOK t fp1 fs l1) (h2 : LocOK t fp2 fs l2)
    (heq : locIndexNat l1 = locIndexNat l2) : l1 = l2 := by
  cases l1 with
  | Reg r1 =>
    cases l2 with
    | Reg r2 =>
      simp only [locIndexNat] at heq
      exact congrArg witness.PhysLoc.Reg (UScalar.eq_of_val_eq heq)
    | SpillSlot off2 =>
      have hlt := locOK_reg_lt_64 h1
      have hge := locIndexNat_ge_64_of_spill off2
      simp only [locIndexNat] at heq hge
      omega
  | SpillSlot off1 =>
    cases l2 with
    | Reg r2 =>
      have hlt := locOK_reg_lt_64 h2
      have hge := locIndexNat_ge_64_of_spill off1
      simp only [locIndexNat] at heq hge
      omega
    | SpillSlot off2 =>
      simp only [LocOK] at h1 h2
      simp only [locIndexNat] at heq
      have hdiv : off1.val.toNat / 8 = off2.val.toNat / 8 := by omega
      have hmod1 : off1.val.toNat % 8 = 0 := by omega
      have hmod2 : off2.val.toNat % 8 = 0 := by omega
      have hnat : off1.val.toNat = off2.val.toNat := by omega
      have hint : off1.val = off2.val := by omega
      exact congrArg witness.PhysLoc.SpillSlot (IScalar.eq_of_val_eq hint)

/-- **8-byte non-overlapping stack slots.** Any two distinct accepted `SpillSlot`s
have completely disjoint `[off, off + 8)` byte intervals inside the stack frame. -/
theorem spill_slots_nonoverlapping_of_ne {t : Target} {fp1 fp2 : Bool} {fs : U32}
    {o1 o2 : I32}
    (h1 : LocOK t fp1 fs (.SpillSlot o1)) (h2 : LocOK t fp2 fs (.SpillSlot o2))
    (hne : o1 ≠ o2) :
    o1.val + 8 ≤ o2.val ∨ o2.val + 8 ≤ o1.val := by
  simp only [LocOK] at h1 h2
  have hval : o1.val ≠ o2.val := fun h => hne (IScalar.eq_of_val_eq h)
  omega

/-- Every accepted `PhysLoc` maps to a valid dense index `< 64 + fs / 8 + 1` and
strictly below `LOC_NONE = U32.max`. -/
theorem locIndexNat_bounds_of_locOK {t : Target} {fp : Bool} {fs : U32}
    {l : witness.PhysLoc} (h : LocOK t fp fs l) :
    locIndexNat l < 64 + fs.val / 8 + 1 ∧ locIndexNat l ≠ U32.max := by
  cases l with
  | Reg r =>
    have hlt := locOK_reg_lt_64 h
    simp only [locIndexNat]
    exact ⟨by omega, by scalar_tac⟩
  | SpillSlot off =>
    simp only [LocOK] at h
    simp only [locIndexNat]
    have hoffMax : off.val < 2 ^ (IScalarTy.I32.numBits - 1) := off.hBounds.2
    have hbits : IScalarTy.I32.numBits = 32 := rfl
    rw [hbits] at hoffMax
    exact ⟨by omega, by scalar_tac⟩

/-- Lookup a value's assigned `PhysLoc` in a `FuncRegAllocWitness` table. -/
def witnessLoc (w : witness.FuncRegAllocWitness) (v : Nat) : Option witness.PhysLoc :=
  (w.assignments.val.find? (fun p => decide (p.1.val = v))).map Prod.snd

/-- Every entry looked up via `witnessLoc` in an accepted witness table satisfies `LocOK`. -/
theorem witnessLoc_locOK {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, AssignOK vt w t k)
    {v : Nat} {l : witness.PhysLoc} (hl : witnessLoc w v = some l) :
    ∃ hv : v < vt.length, LocOK t (isF64 vt[v]) w.frame_size l := by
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
    have hv' : v < vt.length := by rw [← hpred, ← hp]; exact hv
    refine ⟨hv', ?_⟩
    rw [← hl]
    have hEq : (w.assignments.val[k]).2 = p.2 := congrArg Prod.snd hp
    have hIdx : (w.assignments.val[k]).1.val = v := by rw [hp]; exact hpred
    rw [← hEq]
    cases h2 : (w.assignments.val[k]).2 with
    | Reg r =>
      rw [h2] at hloc
      simpa [LocOK, hIdx] using hloc
    | SpillSlot off =>
      rw [h2] at hloc
      simpa [LocOK] using hloc

/-- For any accepted witness table, `locIndexNat` is injective across all assigned values. -/
theorem witnessLoc_locIndex_injective {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {t : Target} (hall : ∀ k < w.assignments.val.length, AssignOK vt w t k)
    {x y : Nat} {lx ly : witness.PhysLoc}
    (hx : witnessLoc w x = some lx) (hy : witnessLoc w y = some ly)
    (heq : locIndexNat lx = locIndexNat ly) : lx = ly := by
  obtain ⟨_, hlx⟩ := witnessLoc_locOK hall hx
  obtain ⟨_, hly⟩ := witnessLoc_locOK hall hy
  exact locIndexNat_injective_on_locOK hlx hly heq

/-- Contract linking a `FuncRegAllocWitness` to the dense `loc` and `is_spill`
arrays constructed by `opt::regcheck::validate_function`. -/
structure LocTableAgrees (w : witness.FuncRegAllocWitness)
    (loc : List U32) (is_spill : List Bool) : Prop where
  toRaw : ∀ v l, witnessLoc w v = some l → locOf loc v = some (locIndexNat l)
  ofRaw : ∀ v i, locOf loc v = some i → ∃ l, witnessLoc w v = some l ∧ locIndexNat l = i
  spillOnly : ∀ v (hv : v < is_spill.length), is_spill[v] = true →
    ∃ off, witnessLoc w v = some (.SpillSlot off)

/-- Construct a concrete `Sim.SsaToMach.LocationView` from an accepted witness table
and its dense `loc` array, directly discharging `LocationView` for `Sim/SsaToMach/RegCheck.lean`. -/
def witnessLocationView {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness} {t : Target}
    {loc : List U32} {is_spill : List Bool} {a : Layout} {f : Nat}
    (hall : ∀ k < w.assignments.val.length, AssignOK vt w t k)
    (htab : LocTableAgrees w loc is_spill)
    (hplace : ∀ v l, witnessLoc w v = some l → a.place f v = physLocToMachLoc l) :
    LocationView a f loc where
  decode := decodeLocIndex
  injective := decodeLocIndex_injective
  agrees := by
    intro x i hi
    obtain ⟨l, hl, rfl⟩ := htab.ofRaw x i hi
    obtain ⟨_, hok⟩ := witnessLoc_locOK hall hl
    rw [hplace x l hl, decodeLocIndex_locIndexNat hok]

/-- **`opt.regcheck.missing_location` → `witnessLoc` totality on reachable defs.**
When `missing_location` returns `false`, every value `v < nv` defined in a reachable
block (`rpo_index[b] ≠ NONE`) has a concrete witness-assigned `PhysLoc` in `w`. -/
theorem missing_location_witnessLoc {w : witness.FuncRegAllocWitness}
    {nv : Usize} {defs : Slice opt.cfg.DefSite} {rpo_index loc : Slice U32}
    {is_spill : List Bool}
    (htab : LocTableAgrees w loc.val is_spill)
    (hmiss : opt.regcheck.missing_location nv defs rpo_index loc = ok false)
    {v b : Nat} (hv : v < nv.val) (hd : v < defs.val.length)
    (hdef : defBlock defs.val[v] = some b)
    (hb : b < rpo_index.val.length) (hreach : rpo_index.val[b] ≠ opt.cfg.NONE) :
    ∃ l, witnessLoc w v = some l := by
  obtain ⟨hl, hne⟩ := missing_location_sound nv defs rpo_index loc hmiss v hv b hd hdef hb hreach
  have hvalNe : loc.val[v].val ≠ U32.max := fun h =>
    hne (UScalar.eq_of_val_eq (by rw [h, none_val]))
  have hraw : locOf loc.val v = some loc.val[v].val := locOf_some hl hvalNe
  obtain ⟨l, hwl, _⟩ := htab.ofRaw v loc.val[v].val hraw
  exact ⟨l, hwl⟩

/-! ## Section 2: Physical `MachEnv` & `EnvAgreement` State Model -/

/-- Physical machine value environment separating GPRs (`0..31`), FPRs (`0..31`,
decoded from `PhysLoc.Reg r` via `r.val - 32`), and 8-byte aligned frame `SpillSlot`s
(indexed by frame byte offset `off.val`, directly aligned with `Spec.Mach.PhysMach`). -/
structure MachEnv (Val : Type) where
  gpr : Nat → Option Val
  fpr : Nat → Option Val
  stack : Int → Option Val

namespace MachEnv

def read {Val : Type} (env : MachEnv Val) : witness.PhysLoc → Option Val
  | .Reg r => if r.val < 32 then env.gpr r.val else env.fpr (r.val - 32)
  | .SpillSlot off => env.stack off.val

def write {Val : Type} (env : MachEnv Val) (l : witness.PhysLoc) (v : Val) : MachEnv Val :=
  match l with
  | .Reg r =>
    if r.val < 32 then
      { env with gpr := fun k => if k = r.val then some v else env.gpr k }
    else
      { env with fpr := fun k => if k = r.val - 32 then some v else env.fpr k }
  | .SpillSlot off =>
    { env with stack := fun k => if k = off.val then some v else env.stack k }

def writeMany {Val : Type} (env : MachEnv Val) : List (witness.PhysLoc × Val) → MachEnv Val
  | [] => env
  | (l, v) :: rest => writeMany (env.write l v) rest

/-- BEAM call-clobber model: calls have NO callee-saved registers, so all GPRs and
FPRs are replaced by arbitrary banks `newGpr`/`newFpr`, while `stack` spill slots
are preserved untouched. -/
def clobberRegs {Val : Type} (env : MachEnv Val)
    (newGpr newFpr : Nat → Option Val) : MachEnv Val :=
  { env with gpr := newGpr, fpr := newFpr }

theorem read_write_same {Val : Type} (env : MachEnv Val) (l : witness.PhysLoc) (v : Val) :
    (env.write l v).read l = some v := by
  cases l with
  | Reg r =>
    unfold write read
    split <;> simp_all
  | SpillSlot off =>
    simp [write, read]

theorem read_write_ne {Val : Type} (env : MachEnv Val) {l1 l2 : witness.PhysLoc} (v : Val)
    (hne : l1 ≠ l2) :
    (env.write l1 v).read l2 = env.read l2 := by
  cases l1 with
  | Reg r1 =>
    cases l2 with
    | Reg r2 =>
      have hr : r1.val ≠ r2.val := fun h => hne (congrArg witness.PhysLoc.Reg (UScalar.eq_of_val_eq h))
      by_cases h1 : r1.val < 32 <;> by_cases h2 : r2.val < 32 <;>
        simp [write, read, h1, h2, Ne.symm hr, show ¬ (r2.val < 32) → ¬ (r1.val < 32) → r2.val - 32 ≠ r1.val - 32 by omega]
    | SpillSlot off2 =>
      by_cases h1 : r1.val < 32 <;> simp [write, read, h1]
  | SpillSlot off1 =>
    cases l2 with
    | Reg r2 =>
      by_cases h2 : r2.val < 32 <;> simp [write, read, h2]
    | SpillSlot off2 =>
      have ho : off1.val ≠ off2.val :=
        fun h => hne (congrArg witness.PhysLoc.SpillSlot (IScalar.eq_of_val_eq h))
      simp [write, read, Ne.symm ho]

theorem read_clobberRegs_spill {Val : Type} (env : MachEnv Val)
    (newGpr newFpr : Nat → Option Val) (off : I32) :
    (env.clobberRegs newGpr newFpr).read (.SpillSlot off) = env.read (.SpillSlot off) := rfl

theorem read_writeMany_of_not_mem {Val : Type} (env : MachEnv Val)
    (writes : List (witness.PhysLoc × Val)) (l : witness.PhysLoc)
    (hnot : ∀ p ∈ writes, p.1 ≠ l) :
    (env.writeMany writes).read l = env.read l := by
  induction writes generalizing env with
  | nil => rfl
  | cons hd tl ih =>
    simp only [writeMany]
    rw [ih (env.write hd.1 hd.2) (fun p hp => hnot p (List.mem_cons_of_mem _ hp))]
    exact read_write_ne env hd.2 (hnot hd (List.mem_cons_self ..))

theorem read_writeMany_at {Val : Type} (env : MachEnv Val)
    (writes : List (witness.PhysLoc × Val))
    (hnodup : ∀ i j (hi : i < writes.length) (hj : j < writes.length), i < j →
      writes[i].1 ≠ writes[j].1)
    {k : Nat} (hk : k < writes.length) :
    (env.writeMany writes).read writes[k].1 = some writes[k].2 := by
  induction writes generalizing env k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [writeMany, List.getElem_cons_zero]
      rw [read_writeMany_of_not_mem]
      · exact read_write_same env hd.1 hd.2
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact (hnodup 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)).symm
    | succ k' =>
      simp only [writeMany, List.getElem_cons_succ]
      exact ih (env.write hd.1 hd.2)
        (fun i j hi hj hij =>
          hnodup (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
        (Nat.lt_of_succ_lt_succ hk)

end MachEnv

/-- SSA value environment mapping `ValId` (`Nat`) to optional values. -/
abbrev SsaEnv (Val : Type) := Nat → Option Val

def ssaWrite {Val : Type} (env : SsaEnv Val) (v : Nat) (x : Val) : SsaEnv Val :=
  fun k => if k = v then some x else env k

def ssaWriteMany {Val : Type} (env : SsaEnv Val) : List (Nat × Val) → SsaEnv Val
  | [] => env
  | (v, x) :: rest => ssaWriteMany (ssaWrite env v x) rest

theorem ssaWriteMany_of_not_mem {Val : Type} (env : SsaEnv Val)
    (writes : List (Nat × Val)) (v : Nat)
    (hnot : ∀ p ∈ writes, p.1 ≠ v) :
    ssaWriteMany env writes v = env v := by
  induction writes generalizing env with
  | nil => rfl
  | cons hd tl ih =>
    simp only [ssaWriteMany]
    rw [ih (ssaWrite env hd.1 hd.2) (fun p hp => hnot p (List.mem_cons_of_mem _ hp))]
    simp [ssaWrite, Ne.symm (hnot hd (List.mem_cons_self ..))]

theorem ssaWriteMany_at {Val : Type} (env : SsaEnv Val)
    (writes : List (Nat × Val))
    (hnodup : ∀ i j (hi : i < writes.length) (hj : j < writes.length), i < j →
      writes[i].1 ≠ writes[j].1)
    {k : Nat} (hk : k < writes.length) :
    ssaWriteMany env writes writes[k].1 = some writes[k].2 := by
  induction writes generalizing env k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [ssaWriteMany, List.getElem_cons_zero]
      rw [ssaWriteMany_of_not_mem]
      · simp [ssaWrite]
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact (hnodup 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)).symm
    | succ k' =>
      simp only [ssaWriteMany, List.getElem_cons_succ]
      exact ih (ssaWrite env hd.1 hd.2)
        (fun i j hi hj hij =>
          hnodup (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
        (Nat.lt_of_succ_lt_succ hk)

/-- **Core `SSA ↔ MachEnv` Agreement Relation.**
At live set `live`, every live SSA value `v` has a witness-assigned `PhysLoc` `l`
whose value in `machEnv` equals `ssaEnv v`. -/
def EnvAgreement {Val : Type} (w : witness.FuncRegAllocWitness) (live : Nat → Bool)
    (ssaEnv : SsaEnv Val) (machEnv : MachEnv Val) : Prop :=
  ∀ v, live v = true → ∃ l, witnessLoc w v = some l ∧ machEnv.read l = ssaEnv v

theorem EnvAgreement.mono {Val : Type} {w : witness.FuncRegAllocWitness}
    {live1 live2 : Nat → Bool} {ssaEnv : SsaEnv Val} {machEnv : MachEnv Val}
    (hsub : ∀ v, live1 v = true → live2 v = true)
    (hag : EnvAgreement w live2 ssaEnv machEnv) :
    EnvAgreement w live1 ssaEnv machEnv :=
  fun v hv => hag v (hsub v hv)

/-! ## Section 3: Single-Instruction, Call-Clobber, Side-Exit & Block-Entry Preservation -/

/-- **Operand Read Agreement (Read-Before-Write).**
Before an instruction executes, every operand `u ∈ usesOf ins` is live in
`stepSet nv live_in ins A`, so `machEnv` holds the exact same value as `ssaEnv`. -/
theorem read_uses_agrees {Val : Type} {w : witness.FuncRegAllocWitness}
    {nv : Nat} {live_in : List opt.util.BitSet} {ins : ssa.SsaInstr} {A : Nat → Bool}
    {ssaEnv : SsaEnv Val} {machEnv : MachEnv Val}
    (hag : EnvAgreement w (stepSet nv live_in ins A) ssaEnv machEnv)
    {u : Nat} (hu : u ∈ usesOf ins) :
    ∃ l, witnessLoc w u = some l ∧ machEnv.read l = ssaEnv u := by
  apply hag u
  unfold stepSet
  simp [hu]

/-- Atomic machine step for one SSA instruction: optionally clobbers all GPRs/FPRs
when `call = true` (BEAM no-callee-saved-register ABI), then writes all defined
results to their witness-assigned physical locations. -/
def machStepInstr {Val : Type} (machEnv : MachEnv Val) (call : Bool)
    (newGpr newFpr : Nat → Option Val) (writes : List (witness.PhysLoc × Val)) : MachEnv Val :=
  let base := if call then machEnv.clobberRegs newGpr newFpr else machEnv
  base.writeMany writes

/-- **Universal Single-Instruction `EnvAgreement` Preservation (Normal Path).**
For ANY instruction `ins` accepted by `opt.regcheck.check_instr` (`InstrSafe`),
including call-like instructions (`call = true`) that arbitrarily clobber ALL
GPRs and FPRs:
- every value `v` live after `ins` (`A v = true`, `v ∉ defsOf ins`) keeps its
  exact physical value untouched (and when `call = true`, sits in a `SpillSlot`);
- every result `d ∈ defsOf ins` lands in its assigned `PhysLoc` with its exact
  new value (with pairwise distinct `PhysLoc`s so multi-result writes never collide);
- therefore `EnvAgreement` is preserved from `stepSet nv live_in ins A` to `A`. -/
theorem stepInstr_preserves_agreement_normal {Val : Type}
    {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {loc : List U32} {is_spill : List Bool} {live_in : List opt.util.BitSet}
    {ins : ssa.SsaInstr} {call : Bool} {A : Nat → Bool}
    (hdom : ∀ v l, witnessLoc w v = some l → v < vt.length)
    (htab : LocTableAgrees w loc is_spill)
    (hsafe : InstrSafe vt.length loc is_spill live_in ins call A)
    {ssaEnv : SsaEnv Val} {machEnv : MachEnv Val}
    (hag : EnvAgreement w (stepSet vt.length live_in ins A) ssaEnv machEnv)
    (newGpr newFpr : Nat → Option Val)
    (defWrites : List (Nat × witness.PhysLoc × Val))
    (hdefsLen : defWrites.length = (defsOf ins).length)
    (hdefsId : ∀ k (hk : k < defWrites.length),
      defWrites[k].1 = (defsOf ins)[k]'(hdefsLen ▸ hk))
    (hdefsLoc : ∀ k (hk : k < defWrites.length),
      witnessLoc w defWrites[k].1 = some defWrites[k].2.1) :
    EnvAgreement w A
      (ssaWriteMany ssaEnv (defWrites.map (fun p => (p.1, p.2.2))))
      (machStepInstr machEnv call newGpr newFpr (defWrites.map (fun p => (p.2.1, p.2.2)))) := by
  have hlocDisj : ∀ i j (hi : i < defWrites.length) (hj : j < defWrites.length), i < j →
      defWrites[i].2.1 ≠ defWrites[j].2.1 := by
    intro i j hi hj hij heq
    have hi' : i < (defsOf ins).length := hdefsLen ▸ hi
    have hj' : j < (defsOf ins).length := hdefsLen ▸ hj
    have hli : locOf loc (defsOf ins)[i] = some (locIndexNat defWrites[i].2.1) := by
      rw [← hdefsId i hi]; exact htab.toRaw _ _ (hdefsLoc i hi)
    have hlj : locOf loc (defsOf ins)[j] = some (locIndexNat defWrites[j].2.1) := by
      rw [← hdefsId j hj]; exact htab.toRaw _ _ (hdefsLoc j hj)
    rcases hsafe.2.1 i j hi' hj' hij with hnone | hne
    · rw [hli] at hnone; cases hnone
    · exact hne (by rw [hli, hlj, heq])
  have hidDisj : ∀ i j (hi : i < defWrites.length) (hj : j < defWrites.length), i < j →
      defWrites[i].1 ≠ defWrites[j].1 := by
    intro i j hi hj hij heq
    have hli := hdefsLoc i hi
    have hlj := hdefsLoc j hj
    rw [heq] at hli
    exact hlocDisj i j hi hj hij (Option.some.inj (hli.symm.trans hlj))
  intro v hvA
  by_cases hvDef : v ∈ defsOf ins
  · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hvDef
    have hk' : k < defWrites.length := hdefsLen.symm ▸ hk
    have hdk : defWrites[k].1 = v := (hdefsId k hk').trans hvk
    refine ⟨defWrites[k].2.1, hdk ▸ hdefsLoc k hk', ?_⟩
    have hm : (machStepInstr machEnv call newGpr newFpr
        (defWrites.map (fun p => (p.2.1, p.2.2)))).read defWrites[k].2.1 = some defWrites[k].2.2 := by
      unfold machStepInstr
      have h := MachEnv.read_writeMany_at
        (if call then machEnv.clobberRegs newGpr newFpr else machEnv)
        (defWrites.map (fun p => (p.2.1, p.2.2)))
        (by
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          simpa only [List.getElem_map] using hlocDisj i j hi hj hij)
        (by simpa only [List.length_map] using hk')
      simpa only [List.getElem_map] using h
    have hs : ssaWriteMany ssaEnv (defWrites.map (fun p => (p.1, p.2.2))) v = some defWrites[k].2.2 := by
      have h := ssaWriteMany_at ssaEnv (defWrites.map (fun p => (p.1, p.2.2)))
        (by
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          simpa only [List.getElem_map] using hidDisj i j hi hj hij)
        (by simpa only [List.length_map] using hk')
      simpa only [List.getElem_map, hdk] using h
    rw [hm, hs]
  · -- `v` is live after `ins` and NOT defined by `ins` → untouched by writes and (if call) spilled.
    have hPre : stepSet vt.length live_in ins A v = true := by
      unfold stepSet; simp [hvA, hvDef]
    obtain ⟨lv, hlv, hread⟩ := hag v hPre
    have hvLt : v < vt.length := hdom v lv hlv
    have hnotWriteSsa : ∀ p ∈ defWrites.map (fun p => (p.1, p.2.2)), p.1 ≠ v := by
      intro p hp heq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hmem : defWrites[k].1 ∈ defsOf ins := by
        rw [hdefsId k hk]; exact List.getElem_mem (hdefsLen ▸ hk)
      exact hvDef (heq ▸ hmem)
    have hnotWriteMach : ∀ p ∈ defWrites.map (fun p => (p.2.1, p.2.2)), p.1 ≠ lv := by
      intro p hp heq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hdMem : defWrites[k].1 ∈ defsOf ins := by
        rw [hdefsId k hk]; exact List.getElem_mem (hdefsLen ▸ hk)
      have hdNe : v ≠ defWrites[k].1 := fun h => hvDef (h ▸ hdMem)
      have hdl := htab.toRaw _ _ (hdefsLoc k hk)
      have hvl := htab.toRaw _ _ hlv
      have heqIdx : locOf loc v = some (locIndexNat defWrites[k].2.1) := by
        rw [hvl, heq]
      exact (hsafe.1 defWrites[k].1 (locIndexNat defWrites[k].2.1) hdMem hdl).1 v hvA hdNe heqIdx
    refine ⟨lv, hlv, ?_⟩
    rw [ssaWriteMany_of_not_mem ssaEnv _ v hnotWriteSsa]
    unfold machStepInstr
    rw [MachEnv.read_writeMany_of_not_mem _ _ lv hnotWriteMach]
    cases hcall : call with
    | false => exact hread
    | true =>
      obtain ⟨hspLen, hspTrue⟩ := hsafe.2.2 hcall v hvLt (by simp [hvA]) hvDef
      obtain ⟨off, hoff⟩ := htab.spillOnly v hspLen hspTrue
      have hlvSpill : lv = .SpillSlot off := Option.some.inj (hlv.symm.trans hoff)
      subst hlvSpill
      simpa only [↓reduceIte, MachEnv.read_clobberRegs_spill] using hread

/-- **Universal Side-Exit `EnvAgreement` Preservation.**
For any instruction `ins` accepted by `check_instr` (`InstrSafe`), every value
`x < vt.length` live into its side exit (`sideIn live_in (sideOf ins) x = true`)
with `x ∉ defsOf ins` retains its exact physical value — even after call clobber
and even if `defsOf ins` are written. -/
theorem stepInstr_preserves_agreement_sideExit {Val : Type}
    {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness}
    {loc : List U32} {is_spill : List Bool} {live_in : List opt.util.BitSet}
    {ins : ssa.SsaInstr} {call : Bool} {A : Nat → Bool}
    (htab : LocTableAgrees w loc is_spill)
    (hsafe : InstrSafe vt.length loc is_spill live_in ins call A)
    {ssaEnv : SsaEnv Val} {machEnv : MachEnv Val}
    (hag : EnvAgreement w (stepSet vt.length live_in ins A) ssaEnv machEnv)
    (newGpr newFpr : Nat → Option Val)
    (defWrites : List (Nat × witness.PhysLoc × Val))
    (hdefsLen : defWrites.length = (defsOf ins).length)
    (hdefsId : ∀ k (hk : k < defWrites.length),
      defWrites[k].1 = (defsOf ins)[k]'(hdefsLen ▸ hk))
    (hdefsLoc : ∀ k (hk : k < defWrites.length),
      witnessLoc w defWrites[k].1 = some defWrites[k].2.1)
    {x : Nat} (hxLt : x < vt.length)
    (hxSide : sideIn live_in (sideOf ins) x = true)
    (hxNotDef : x ∉ defsOf ins) :
    ∃ l, witnessLoc w x = some l ∧
      (machStepInstr machEnv call newGpr newFpr
        (defWrites.map (fun p => (p.2.1, p.2.2)))).read l = ssaEnv x := by
  have hPre : stepSet vt.length live_in ins A x = true := by
    unfold stepSet; simp [hxLt, hxSide]
  obtain ⟨lx, hlx, hread⟩ := hag x hPre
  have hnotWriteMach : ∀ p ∈ defWrites.map (fun p => (p.2.1, p.2.2)), p.1 ≠ lx := by
    intro p hp heq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hdMem : defWrites[k].1 ∈ defsOf ins := by
      rw [hdefsId k hk]; exact List.getElem_mem (hdefsLen ▸ hk)
    have hdNe : x ≠ defWrites[k].1 := fun h => hxNotDef (h ▸ hdMem)
    have hdl := htab.toRaw _ _ (hdefsLoc k hk)
    have hxl := htab.toRaw _ _ hlx
    have heqIdx : locOf loc x = some (locIndexNat defWrites[k].2.1) := by
      rw [hxl, heq]
    exact (hsafe.1 defWrites[k].1 (locIndexNat defWrites[k].2.1) hdMem hdl).2 x hxSide hdNe heqIdx
  refine ⟨lx, hlx, ?_⟩
  unfold machStepInstr
  rw [MachEnv.read_writeMany_of_not_mem _ _ lx hnotWriteMach]
  cases hcall : call with
  | false => exact hread
  | true =>
    obtain ⟨hspLen, hspTrue⟩ := hsafe.2.2 hcall x hxLt (by simp [hxSide]) hxNotDef
    obtain ⟨off, hoff⟩ := htab.spillOnly x hspLen hspTrue
    have hlxSpill : lx = .SpillSlot off := Option.some.inj (hlx.symm.trans hoff)
    subst hlxSpill
    simpa only [↓reduceIte, MachEnv.read_clobberRegs_spill] using hread

/-- **Universal Block-Entry Parallel Parameter Write Preservation (`ParamsSafe`).**
Given `ParamsSafe loc params A`, writing block parameters in parallel preserves
`EnvAgreement` from `A \ params` to `A`. -/
theorem enterBlock_preserves_agreement {Val : Type}
    {w : witness.FuncRegAllocWitness} {loc : List U32} {is_spill : List Bool}
    {params : List ssa.ValId} {A : Nat → Bool}
    (htab : LocTableAgrees w loc is_spill)
    (hsafe : ParamsSafe loc params A)
    {ssaEnv : SsaEnv Val} {machEnv : MachEnv Val}
    (hag : EnvAgreement w (fun v => A v && decide (v ∉ params.map (·.val))) ssaEnv machEnv)
    (paramWrites : List (Nat × witness.PhysLoc × Val))
    (hLen : paramWrites.length = params.length)
    (hId : ∀ k (hk : k < paramWrites.length),
      paramWrites[k].1 = (params[k]'(hLen ▸ hk)).val)
    (hLoc : ∀ k (hk : k < paramWrites.length),
      witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) :
    EnvAgreement w A
      (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
      (machEnv.writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))) := by
  have hlocDisj : ∀ i j (hi : i < paramWrites.length) (hj : j < paramWrites.length), i < j →
      paramWrites[i].2.1 ≠ paramWrites[j].2.1 := by
    intro i j hi hj hij heq
    have hi' : i < params.length := hLen ▸ hi
    have hj' : j < params.length := hLen ▸ hj
    have hli : locOf loc params[i].val = some (locIndexNat paramWrites[i].2.1) := by
      rw [← hId i hi]; exact htab.toRaw _ _ (hLoc i hi)
    have hlj : locOf loc params[j].val = some (locIndexNat paramWrites[j].2.1) := by
      rw [← hId j hj]; exact htab.toRaw _ _ (hLoc j hj)
    exact (hsafe i hi' (locIndexNat paramWrites[i].2.1) hli).2 j hj' hij (by rw [hlj, heq])
  have hidDisj : ∀ i j (hi : i < paramWrites.length) (hj : j < paramWrites.length), i < j →
      paramWrites[i].1 ≠ paramWrites[j].1 := by
    intro i j hi hj hij heq
    have hli := hLoc i hi
    have hlj := hLoc j hj
    rw [heq] at hli
    exact hlocDisj i j hi hj hij (Option.some.inj (hli.symm.trans hlj))
  intro v hvA
  by_cases hvPar : v ∈ params.map (·.val)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hvPar
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hk' : k < paramWrites.length := hLen.symm ▸ hk
    have hpk : paramWrites[k].1 = params[k].val := hId k hk'
    refine ⟨paramWrites[k].2.1, hpk ▸ hLoc k hk', ?_⟩
    have hm : (machEnv.writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))).read
        paramWrites[k].2.1 = some paramWrites[k].2.2 := by
      have h := MachEnv.read_writeMany_at machEnv (paramWrites.map (fun p => (p.2.1, p.2.2)))
        (by
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          simpa only [List.getElem_map] using hlocDisj i j hi hj hij)
        (by simpa only [List.length_map] using hk')
      simpa only [List.getElem_map] using h
    have hs : ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))) params[k].val =
        some paramWrites[k].2.2 := by
      have h := ssaWriteMany_at ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
        (by
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          simpa only [List.getElem_map] using hidDisj i j hi hj hij)
        (by simpa only [List.length_map] using hk')
      simpa only [List.getElem_map, hpk] using h
    rw [hm, hs]
  · have hPre : (A v && decide (v ∉ params.map (·.val))) = true := by simp [hvA, hvPar]
    obtain ⟨lv, hlv, hread⟩ := hag v hPre
    have hnotSsa : ∀ p ∈ paramWrites.map (fun p => (p.1, p.2.2)), p.1 ≠ v := by
      intro p hp heq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hmem : paramWrites[k].1 ∈ params.map (·.val) := by
        rw [hId k hk]; exact List.mem_map.mpr ⟨params[k]'(hLen ▸ hk), List.getElem_mem _, rfl⟩
      exact hvPar (heq ▸ hmem)
    have hnotMach : ∀ p ∈ paramWrites.map (fun p => (p.2.1, p.2.2)), p.1 ≠ lv := by
      intro p hp heq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hk' : k < params.length := hLen ▸ hk
      have hmem : params[k].val ∈ params.map (·.val) :=
        List.mem_map.mpr ⟨params[k], List.getElem_mem hk', rfl⟩
      have hne : v ≠ params[k].val := fun h => hvPar (h ▸ hmem)
      have hpl : locOf loc params[k].val = some (locIndexNat paramWrites[k].2.1) := by
        rw [← hId k hk]; exact htab.toRaw _ _ (hLoc k hk)
      have hvl : locOf loc v = some (locIndexNat paramWrites[k].2.1) := by
        rw [htab.toRaw _ _ hlv, heq]
      exact (hsafe k hk' (locIndexNat paramWrites[k].2.1) hpl).1 v hvA hne hvl
    refine ⟨lv, hlv, ?_⟩
    rw [ssaWriteMany_of_not_mem ssaEnv _ v hnotSsa,
      MachEnv.read_writeMany_of_not_mem machEnv _ lv hnotMach]
    exact hread

/-! ## Section 4: Connecting `opt.regcheck.block_live_in` (`PostFix`) to `walk` -/

private theorem insert_all_spec (live : opt.util.BitSet) (vs : Slice ssa.ValId)
    (out : opt.util.BitSet) (h : opt.regcheck.insert_all live vs = ok out) :
    ∀ j, bmem out j = (bmem live j || decide (j ∈ vs.val.map (·.val))) := by
  unfold opt.regcheck.insert_all opt.regcheck.insert_all_loop at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Usize) => vs.val.length - z.2.val)
    (fun z => z.2.val ≤ vs.val.length ∧
      ∀ j, bmem z.1 j = (bmem live j || decide (j ∈ (vs.val.take z.2.val).map (·.val))))
    (fun r => ∀ j, bmem r j = (bmem live j || decide (j ∈ vs.val.map (·.val))))
    ?_ _ _ ⟨by simp, fun j => by simp⟩ h
  rintro ⟨st, k⟩ ⟨hk, hinv⟩
  simp only at hk hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.insert_all_loop.body] at hy
    split at hy
    · simp [bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have hkEq : k.val = vs.val.length := by scalar_tac
      rw [hkEq, List.take_length] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.insert_all_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < vs.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨_, hvi'⟩ := sidx_ok _ _ _ hvi
      simp only [lift, bind_ok] at hx'
      obtain ⟨s1, hins, hinsMem⟩ := insert_spec st (UScalar.cast .Usize vi)
      rw [hins, bind_ok] at hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [hinsMem j, hinv j, cast_usize, hvi', hk1v, List.take_add_one,
        List.getElem?_eq_getElem hkl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton]
      by_cases hj : j = vs.val[k.val].val <;> simp [hj]
    · simp at hx'

private theorem clear_loop_spec (ds : alloc.vec.Vec ssa.ValId) (live out : opt.util.BitSet)
    (h : opt.regcheck.block_live_in_loop0_loop0 live ds 0#usize = ok out) :
    ∀ j, bmem out j = (bmem live j && decide (j ∉ ds.val.map (·.val))) := by
  unfold opt.regcheck.block_live_in_loop0_loop0 at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Usize) => ds.val.length - z.2.val)
    (fun z => z.2.val ≤ ds.val.length ∧
      ∀ j, bmem z.1 j = (bmem live j && decide (j ∉ (ds.val.take z.2.val).map (·.val))))
    (fun r => ∀ j, bmem r j = (bmem live j && decide (j ∉ ds.val.map (·.val))))
    ?_ _ _ ⟨by simp, fun j => by simp⟩ h
  rintro ⟨st, k⟩ ⟨hk, hinv⟩
  simp only at hk hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.block_live_in_loop0_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have hkEq : k.val = ds.val.length := by scalar_tac
      rw [hkEq, List.take_length] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.block_live_in_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨_, hvi'⟩ := vidx_ok _ _ _ hvi
      simp only [lift, bind_ok] at hx'
      obtain ⟨s1, hclr, hclrMem⟩ := clear_spec st (UScalar.cast .Usize vi)
      rw [hclr, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [hclrMem j, hinv j, cast_usize, hvi', hk1v, List.take_add_one,
        List.getElem?_eq_getElem hkl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton]
      by_cases hj : j = ds.val[k.val].val <;> simp [hj]
    · simp at hx'

private theorem clear_params_loop_spec (ps : alloc.vec.Vec ssa.ValId) (live out : opt.util.BitSet)
    (h : opt.regcheck.block_live_in_loop1 ps live 0#usize = ok out) :
    ∀ j, bmem out j = (bmem live j && decide (j ∉ ps.val.map (·.val))) := by
  unfold opt.regcheck.block_live_in_loop1 at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Usize) => ps.val.length - z.2.val)
    (fun z => z.2.val ≤ ps.val.length ∧
      ∀ j, bmem z.1 j = (bmem live j && decide (j ∉ (ps.val.take z.2.val).map (·.val))))
    (fun r => ∀ j, bmem r j = (bmem live j && decide (j ∉ ps.val.map (·.val))))
    ?_ _ _ ⟨by simp, fun j => by simp⟩ h
  rintro ⟨st, k⟩ ⟨hk, hinv⟩
  simp only at hk hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.block_live_in_loop1.body] at hy
    split at hy
    · simp [bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have hkEq : k.val = ps.val.length := by scalar_tac
      rw [hkEq, List.take_length] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.block_live_in_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < ps.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨_, hvi'⟩ := vidx_ok _ _ _ hvi
      simp only [lift, bind_ok] at hx'
      obtain ⟨s1, hclr, hclrMem⟩ := clear_spec st (UScalar.cast .Usize vi)
      rw [hclr, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [hclrMem j, hinv j, cast_usize, hvi', hk1v, List.take_add_one,
        List.getElem?_eq_getElem hkl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton]
      by_cases hj : j = ps.val[k.val].val <;> simp [hj]
    · simp at hx'

/-- **Exact bridge between `opt.regcheck.block_live_in` and `InterfProofs.walk`.**
Every value live at block entry (`W 0 j = true`) that is not a block parameter
is contained in `block_live_in f b live_in`. -/
theorem block_live_in_covers_walk {f : ssa.SsaFunction} {b : Usize}
    {live_in : Slice opt.util.BitSet} {li : opt.util.BitSet}
    (hli : opt.regcheck.block_live_in f b live_in = ok li)
    {hb : b.val < f.blocks.val.length}
    {succ : alloc.vec.Vec ssa.BlockId} {tu : alloc.vec.Vec ssa.ValId}
    (hsucc : opt.ir.term_succs (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ)
    (htu : opt.ir.term_uses (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu) :
    let blk := f.blocks.val[b.val]
    let LO := unionAt live_in.val succ.val
    let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
    ∀ j, (W 0 j && decide (j ∉ blk.params.val.map (·.val))) = true → bmem li j = true := by
  intro blk LO W
  unfold opt.regcheck.block_live_in at hli
  rw [bind_eq_ok] at hli; obtain ⟨blk', hblk', hli⟩ := hli
  obtain ⟨_, hblkEq⟩ := vidx_ok _ _ _ hblk'
  have hblkEq' : blk' = blk := hblkEq
  subst hblkEq'
  rw [bind_eq_ok] at hli; obtain ⟨live0, hlive0, hli⟩ := hli
  obtain ⟨_, succ', hsucc', hlo'⟩ := live_out_ok f b live_in live0 hlive0
  have hsuccEq : succ' = succ := ok_injective (hsucc'.symm.trans hsucc)
  rw [hsuccEq] at hlo'
  rw [bind_eq_ok] at hli; obtain ⟨tmp, htmp, hli⟩ := hli
  have htmpEq : tmp = tu := ok_injective (htmp.symm.trans htu)
  rw [htmpEq] at hli
  rw [bind_eq_ok] at hli; obtain ⟨live1, hlive1, hli⟩ := hli
  have hlive1Mem := insert_all_spec live0 (alloc.vec.Vec.deref tu) live1 hlive1
  rw [bind_eq_ok] at hli; obtain ⟨live2, hlive2, hli⟩ := hli
  have hlive3Mem := clear_params_loop_spec blk.params live2 li hli
  have hwalkCov : ∀ j, W 0 j = true → bmem live2 j = true := by
    unfold opt.regcheck.block_live_in_loop0 at hlive2
    refine loop_ind _ (fun (z : opt.util.BitSet × Usize) => z.2.val)
      (fun z => z.2.val ≤ blk.instrs.val.length ∧
        ∀ j, W z.2.val j = true → bmem z.1 j = true)
      (fun r => ∀ j, W 0 j = true → bmem r j = true)
      ?_ _ _ ⟨by simp, fun j hj => by
        have hEnd : W (alloc.vec.Vec.len blk.instrs).val = fun x => LO x || decide (x ∈ dsN tu) :=
          walk_end _ _ _ _ _ (by simp)
        rw [hEnd] at hj
        rw [hlive1Mem j, hlo' j]
        simpa [dsN, deref_val] using hj⟩ hlive2
    rintro ⟨st, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv
    constructor
    · intro y hy
      simp only [opt.regcheck.block_live_in_loop0.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨_, _, hy⟩ := hy
        obtain ⟨o, _, hy⟩ := hy
        cases o <;> simp [bind_eq_ok, lift, uncurry_apply_pair] at hy
      · rename_i hz; simp at hy; subst hy
        have hz' : i.val = 0 := by scalar_tac
        rw [hz'] at hinv; exact hinv
    · intro x' hx'
      simp only [opt.regcheck.block_live_in_loop0.body] at hx'
      split at hx'
      · rename_i hpos
        rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
        have hi1v : i1.val = i.val - 1 := by
          have := (InterfProofs.spec_iff_ok _ _).1 (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
          obtain ⟨z, hz, hzv⟩ := this; rw [hz] at hi1; simp at hi1; subst hi1; simp at hzv; exact hzv.1
        have hipos : 0 < i.val := by scalar_tac
        have hi1Lt : i1.val < blk.instrs.val.length := by omega
        rw [bind_eq_ok] at hx'; obtain ⟨si, hsi, hx'⟩ := hx'
        obtain ⟨_, hsi'⟩ := vidx_ok _ _ _ hsi
        rw [bind_eq_ok] at hx'; obtain ⟨ds, hds, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨st1, hst1, hx'⟩ := hx'
        have hst1Mem := clear_loop_spec ds st st1 hst1
        rw [bind_eq_ok] at hx'; obtain ⟨si1, hsi1, hx'⟩ := hx'
        obtain ⟨_, hsi1'⟩ := vidx_ok _ _ _ hsi1
        rw [bind_eq_ok] at hx'; obtain ⟨us, hus, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨st2, hst2, hx'⟩ := hx'
        have hst2Mem := insert_all_spec st1 (alloc.vec.Vec.deref us) st2 hst2
        rw [bind_eq_ok] at hx'; obtain ⟨side, hside, hx'⟩ := hx'
        have hstepEq : W i1.val = stepSet f.val_types.val.length live_in.val blk.instrs.val[i1.val]
            (W i.val) := by
          have h := walk_step f.val_types.val.length live_in.val blk.instrs.val
            (fun j => LO j || decide (j ∈ dsN tu)) i1.val hi1Lt
          simpa [show i1.val + 1 = i.val by omega] using h
        have hdEq : defsOf blk.instrs.val[i1.val] = ds.val.map (·.val) := by
          rw [← hsi']; exact defsOf_eq hds
        have huEq : usesOf blk.instrs.val[i1.val] = us.val.map (·.val) := by
          rw [← hsi1']; exact usesOf_eq hus
        have hsEq : sideOf blk.instrs.val[i1.val] = side := by
          rw [← hsi1']; exact sideOf_eq hside
        cases side with
        | none =>
          simp at hx'; subst hx'
          refine ⟨⟨by simp; omega, fun j hj => ?_⟩, by simp; omega⟩
          rw [hstepEq] at hj
          simp only [stepSet, hdEq, huEq, hsEq, sideIn, Bool.and_false, Bool.or_false,
            Bool.or_eq_true, Bool.and_eq_true] at hj
          rw [hst2Mem j, hst1Mem j, deref_val]
          rcases hj with ⟨hW, hnd⟩ | hu
          · simp only [hinv j hW, hnd, Bool.true_and, Bool.true_or]
          · simp only [hu, Bool.or_true]
        | some tgt =>
          simp only [lift, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
          obtain ⟨htgtLt, hbs'⟩ := sidx_ok _ _ _ hbs
          obtain ⟨_, st3, hun, hunMem⟩ := union_spec st2 bs
          rw [hun, bind_ok] at hx'
          simp only [uncurry_apply_pair] at hx'
          simp at hx'; subst hx'
          refine ⟨⟨by simp; omega, fun j hj => ?_⟩, by simp; omega⟩
          rw [hstepEq] at hj
          simp only [stepSet, hdEq, huEq, hsEq, sideIn, bsAt,
            Bool.or_eq_true, Bool.and_eq_true] at hj
          rw [hunMem j, hst2Mem j, hst1Mem j, deref_val]
          rcases hj with (⟨hW, hnd⟩ | hu) | ⟨_, hsd⟩
          · simp only [hinv j hW, hnd, Bool.true_and, Bool.true_or]
          · simp only [hu, Bool.or_true, Bool.true_or]
          · rw [cast_usize] at htgtLt
            simp only [htgtLt, ↓reduceDIte] at hsd
            rw [hbs']
            simpa [cast_usize] using Or.inr hsd
      · simp at hx'
  intro j hj
  simp only [Bool.and_eq_true] at hj
  rw [hlive3Mem j, hwalkCov j hj.1, hj.2]
  rfl

/-- **Postfix-to-BlockEntry `EnvAgreement` Bridge.**
Combining `liveness_is_postfix_sound` (`PostFix`) with `block_live_in_covers_walk`:
`EnvAgreement` on `live_in[b]` implies `EnvAgreement` on `W 0 \ blk.params`. -/
theorem postfix_live_in_implies_blockEntry_agreement {Val : Type}
    {w : witness.FuncRegAllocWitness} {f : ssa.SsaFunction} {b : Usize}
    {live_in : Slice opt.util.BitSet}
    (hpost : PostFix f live_in b)
    {hb : b.val < f.blocks.val.length}
    {succ : alloc.vec.Vec ssa.BlockId} {tu : alloc.vec.Vec ssa.ValId}
    (hsucc : opt.ir.term_succs (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ)
    (htu : opt.ir.term_uses (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu)
    {ssaEnv : SsaEnv Val} {machEnv : MachEnv Val}
    (hag : ∀ hbIn : b.val < live_in.val.length,
      EnvAgreement w (bmem live_in.val[b.val]) ssaEnv machEnv) :
    let blk := f.blocks.val[b.val]
    let LO := unionAt live_in.val succ.val
    let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
    EnvAgreement w (fun j => W 0 j && decide (j ∉ blk.params.val.map (·.val))) ssaEnv machEnv := by
  obtain ⟨li, hli, hbIn, hsub⟩ := hpost
  exact (hag hbIn).mono (fun j hj => hsub j (block_live_in_covers_walk hli hsucc htu j hj))

/-! ## Section 5: Whole-Block & Inter-Block CFG `EnvAgreement` Soundness -/

/-- One step's runtime payload when executing instruction `k` of a block:
the values produced for `defsOf blk.instrs[k]` plus (when `call = true`) arbitrary
post-call GPR/FPR register banks modeling BEAM's no-callee-saved-register ABI. -/
structure InstrExecData (Val : Type) (w : witness.FuncRegAllocWitness) (ins : ssa.SsaInstr) where
  defWrites : List (Nat × witness.PhysLoc × Val)
  lenEq : defWrites.length = (defsOf ins).length
  idEq : ∀ k (hk : k < defWrites.length), defWrites[k].1 = (defsOf ins)[k]'(lenEq ▸ hk)
  locEq : ∀ k (hk : k < defWrites.length), witnessLoc w defWrites[k].1 = some defWrites[k].2.1
  callClobberGpr : Nat → Option Val
  callClobberFpr : Nat → Option Val

/-- Execute instructions `0..k` of `blk` in lockstep on `ssaEnv` and `machEnv`. -/
def execPrefix {Val : Type} {w : witness.FuncRegAllocWitness}
    (blk : ssa.SsaBlock) (calls : List Bool)
    (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData Val w blk.instrs.val[k])
    (ssaEnv : SsaEnv Val) (machEnv : MachEnv Val) :
    (k : Nat) → k ≤ blk.instrs.val.length → SsaEnv Val × MachEnv Val
  | 0, _ => (ssaEnv, machEnv)
  | k + 1, hk =>
    let (sPrev, mPrev) := execPrefix blk calls stepData ssaEnv machEnv k (Nat.le_of_succ_le hk)
    let d := stepData k (Nat.lt_of_succ_le hk)
    let isCall := calls.getD k false
    (ssaWriteMany sPrev (d.defWrites.map (fun p => (p.1, p.2.2))),
      machStepInstr mPrev isCall d.callClobberGpr d.callClobberFpr
        (d.defWrites.map (fun p => (p.2.1, p.2.2))))

/-- **Whole-Block Instruction Sequence `EnvAgreement` Preservation.**
For EVERY block `b = rpo[r]` accepted by `opt.regcheck.check_interference` and
every prefix `k ≤ blk.instrs.val.length`:
1. `EnvAgreement w (W k)` holds on `(s_k, m_k)`;
2. Before every instruction `k < blk.instrs.val.length`, every operand `u ∈ usesOf blk.instrs[k]`
   reads the exact same value from `m_k` as from `s_k`;
3. At the block end (`k = blk.instrs.val.length`), every terminator operand `u ∈ dsN tu`
   reads the exact same value from `m_end` as from `s_end`, AND for every successor
   `s ∈ succ`, `EnvAgreement w (bmem live_in[s])` holds! -/
theorem execBlock_preserves_agreement {Val : Type}
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness}
    {nlocs : Usize} {loc : Slice U32} {is_spill : Slice Bool}
    {live_in : Slice opt.util.BitSet} {rpo : Slice U32}
    {calls : Slice (alloc.vec.Vec Bool)}
    (hdom : ∀ v l, witnessLoc w v = some l → v < f.val_types.val.length)
    (htab : LocTableAgrees w loc.val is_spill.val)
    (hll : loc.val.length ≤ U32.max)
    (hnv : f.val_types.val.length ≤ U32.max + 1)
    (hinterf : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8)
    {r : Nat} (hr : r < rpo.val.length) :
    ∃ (hb : rpo.val[r].val < f.blocks.val.length)
      (hc : rpo.val[r].val < calls.val.length)
      (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId),
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      let LO := unionAt live_in.val succ.val
      let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
      ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData Val w blk.instrs.val[k])
        (ssaEnv : SsaEnv Val) (machEnv : MachEnv Val),
        EnvAgreement w (W 0) ssaEnv machEnv →
        (∀ k (hk : k ≤ blk.instrs.val.length),
          let st := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssaEnv machEnv k hk
          EnvAgreement w (W k) st.1 st.2) ∧
        (∀ k (hk : k < blk.instrs.val.length),
          let st := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssaEnv machEnv k (Nat.le_of_lt hk)
          (∀ u ∈ usesOf blk.instrs.val[k],
            ∃ l, witnessLoc w u = some l ∧ st.2.read l = st.1 u) ∧
          (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
            let stNext := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssaEnv machEnv (k + 1) hk
            ∀ x, x < f.val_types.val.length → bmem live_in.val[tgt.val] x = true →
              x ∉ defsOf blk.instrs.val[k] →
              ∃ l, witnessLoc w x = some l ∧ stNext.2.read l = st.1 x)) ∧
        (let stEnd := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssaEnv machEnv
            blk.instrs.val.length le_rfl;
          (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ stEnd.2.read l = stEnd.1 u) ∧
          (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
            EnvAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2)) := by
  obtain ⟨hb, hc, succ, tu, hsucc, htu, _, hisafe, _, _⟩ :=
    check_interference_sound f nlocs loc is_spill live_in rpo calls hll hnv hinterf r hr
  refine ⟨hb, hc, succ, tu, hsucc, htu, ?_⟩
  intro blk LO W stepData ssaEnv machEnv hag0
  have hprefix : ∀ k (hk : k ≤ blk.instrs.val.length),
      let st := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssaEnv machEnv k hk
      EnvAgreement w (W k) st.1 st.2 := by
    intro k
    induction k with
    | zero => intro _; exact hag0
    | succ k ih =>
      intro hk
      have hkLt : k < blk.instrs.val.length := Nat.lt_of_succ_le hk
      have hagK := ih (Nat.le_of_succ_le hk)
      obtain ⟨hc', hsafeK⟩ := hisafe k hkLt
      have hWstep : W k = stepSet f.val_types.val.length live_in.val blk.instrs.val[k] (W (k + 1)) :=
        walk_step _ _ _ _ k hkLt
      rw [hWstep] at hagK
      have hgetD : (calls.val[rpo.val[r].val]).val.getD k false = (calls.val[rpo.val[r].val]).val[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']
      let d := stepData k hkLt
      have hnext := stepInstr_preserves_agreement_normal hdom htab hsafeK hagK
        d.callClobberGpr d.callClobberFpr d.defWrites d.lenEq d.idEq d.locEq
      simpa only [execPrefix, hgetD] using hnext
  refine ⟨hprefix, ?_, ?_, ?_⟩
  · intro k hk st
    have hagK := hprefix k (Nat.le_of_lt hk)
    dsimp only [W] at hagK
    rw [walk_step _ _ _ _ k hk] at hagK
    refine ⟨fun u hu => read_uses_agrees hagK hu, ?_⟩
    intro tgt htgt htgtLt stNext x hxLt hxLive hxNotDef
    obtain ⟨hc', hsafeK⟩ := hisafe k hk
    have hgetD : (calls.val[rpo.val[r].val]).val.getD k false = (calls.val[rpo.val[r].val]).val[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']
    have hxSide : sideIn live_in.val (sideOf blk.instrs.val[k]) x = true := by
      simp [sideIn, htgt, bsAt, htgtLt, hxLive]
    let d := stepData k hk
    have hse := stepInstr_preserves_agreement_sideExit htab hsafeK hagK
      d.callClobberGpr d.callClobberFpr d.defWrites d.lenEq d.idEq d.locEq
      hxLt hxSide hxNotDef
    simpa only [stNext, execPrefix, hgetD] using hse
  · intro u hu
    have hagEnd := hprefix blk.instrs.val.length le_rfl
    dsimp only [W] at hagEnd
    rw [walk_end _ _ _ _ _ le_rfl] at hagEnd
    exact hagEnd u (by simp [hu])
  · intro s hs hsLt
    have hagEnd := hprefix blk.instrs.val.length le_rfl
    dsimp only [W] at hagEnd
    rw [walk_end _ _ _ _ _ le_rfl] at hagEnd
    refine hagEnd.mono (fun j hj => ?_)
    have hLO : LO j = true := by
      unfold LO unionAt
      exact List.any_eq_true.mpr ⟨s, hs, by simp [bsAt, hsLt, hj]⟩
    simp [hLO]

/-- **End-to-End Inter-Block CFG `EnvAgreement` Preservation (`regcheck_cfg_sound`).**
Combines ALL FOUR `opt.regcheck` verification stages (`check_assignments` +
`liveness_is_postfix` + `check_interference` + `ParamsSafe`):
for ANY reachable block `b = rpo[r]`, starting from `EnvAgreement` on `live_in[b]`,
writing block parameters `blk.params` in parallel and executing every instruction
`0..blk.instrs.length` (with arbitrary full GPR/FPR clobbers on call-like instructions)
preserves `EnvAgreement` at every instruction operand read, every terminator operand
read, and into `live_in[s]` for EVERY successor `s` of `b`! -/
theorem regcheck_cfg_sound_of_tab {Val : Type}
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness}
    {nlocs : Usize} {loc : Slice U32} {is_spill : Slice Bool}
    {live_in : Slice opt.util.BitSet} {rpo : Slice U32}
    {calls : Slice (alloc.vec.Vec Bool)}
    (hdom : ∀ v l, witnessLoc w v = some l → v < f.val_types.val.length)
    (htab : LocTableAgrees w loc.val is_spill.val)
    (hpost : opt.regcheck.liveness_is_postfix f live_in rpo = ok true)
    (hll : loc.val.length ≤ U32.max)
    (hnv : f.val_types.val.length ≤ U32.max + 1)
    (hinterf : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8)
    {r : Nat} (hr : r < rpo.val.length) :
    ∃ (hb : rpo.val[r].val < f.blocks.val.length)
      (hc : rpo.val[r].val < calls.val.length)
      (hbIn : rpo.val[r].val < live_in.val.length)
      (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId),
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      ∀ (paramWrites : List (Nat × witness.PhysLoc × Val))
        (hPLen : paramWrites.length = blk.params.val.length),
        (∀ k (hk : k < paramWrites.length),
          paramWrites[k].1 = (blk.params.val[k]'(hPLen ▸ hk)).val) →
        (∀ k (hk : k < paramWrites.length),
          witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) →
        ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData Val w blk.instrs.val[k])
        (ssaEnv : SsaEnv Val) (machEnv : MachEnv Val),
        EnvAgreement w (bmem live_in.val[rpo.val[r].val]) ssaEnv machEnv →
        let ssa0 := ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
        let mach0 := machEnv.writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))
        let stEnd := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 mach0
            blk.instrs.val.length le_rfl
        (∀ k (hk : k < blk.instrs.val.length),
          let st := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 mach0 k (Nat.le_of_lt hk)
          (∀ u ∈ usesOf blk.instrs.val[k],
            ∃ l, witnessLoc w u = some l ∧ st.2.read l = st.1 u) ∧
          (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
            let stNext := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 mach0 (k + 1) hk
            ∀ x, x < f.val_types.val.length → bmem live_in.val[tgt.val] x = true →
              x ∉ defsOf blk.instrs.val[k] →
              ∃ l, witnessLoc w x = some l ∧ stNext.2.read l = st.1 x)) ∧
        (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ stEnd.2.read l = stEnd.1 u) ∧
        (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
          EnvAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2) := by
  have hpf := liveness_is_postfix_sound f live_in rpo hpost r hr
  obtain ⟨li, hli, hbInCast, hsub⟩ := hpf
  have hbIn : rpo.val[r].val < live_in.val.length := by simpa [cast_usize] using hbInCast
  obtain ⟨hb, hc, succ, tu, hsucc, htu, _, _, _, hparams⟩ :=
    check_interference_sound f nlocs loc is_spill live_in rpo calls hll hnv hinterf r hr
  obtain ⟨hb', hc', succ', tu', hsucc', htu', hblock⟩ :=
    execBlock_preserves_agreement (Val := Val) hdom htab hll hnv hinterf hr
  have hsuccEq : succ' = succ := ok_injective (hsucc'.symm.trans hsucc)
  have htuEq : tu' = tu := ok_injective (htu'.symm.trans htu)
  subst succ' tu'
  refine ⟨hb, hc, hbIn, succ, tu, hsucc, htu, ?_⟩
  intro blk paramWrites hPLen hPId hPLoc stepData ssaEnv machEnv hagIn
  have hagEntry : EnvAgreement w
      (fun j => walk f.val_types.val.length live_in.val (f.blocks.val[rpo.val[r].val]).instrs.val
        (fun x => unionAt live_in.val succ.val x || decide (x ∈ dsN tu)) 0 j &&
        decide (j ∉ (f.blocks.val[rpo.val[r].val]).params.val.map (·.val)))
      ssaEnv machEnv := by
    have hcov := block_live_in_covers_walk (b := UScalar.cast .Usize rpo.val[r]) hli
      (hb := by simpa [cast_usize] using hb)
      (by simpa [cast_usize] using hsucc)
      (by simpa [cast_usize] using htu)
    refine hagIn.mono (fun j hj => ?_)
    have h1 := hsub j (by simpa [cast_usize] using hcov j (by simpa [cast_usize] using hj))
    simpa [cast_usize] using h1
  have hag0 := enterBlock_preserves_agreement htab hparams hagEntry paramWrites hPLen hPId hPLoc
  exact (hblock stepData _ _ hag0).2

theorem regcheck_cfg_sound {Val : Type}
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness} {t : Target}
    {nlocs : Usize} {loc : Slice U32} {is_spill : Slice Bool}
    {live_in : Slice opt.util.BitSet} {rpo : Slice U32}
    {calls : Slice (alloc.vec.Vec Bool)}
    (hassign : opt.regcheck.check_assignments (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK)
    (htab : LocTableAgrees w loc.val is_spill.val)
    (hpost : opt.regcheck.liveness_is_postfix f live_in rpo = ok true)
    (hll : loc.val.length ≤ U32.max)
    (hnv : f.val_types.val.length ≤ U32.max + 1)
    (hinterf : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8)
    {r : Nat} (hr : r < rpo.val.length) :
    ∃ (hb : rpo.val[r].val < f.blocks.val.length)
      (hc : rpo.val[r].val < calls.val.length)
      (hbIn : rpo.val[r].val < live_in.val.length)
      (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId),
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      ∀ (paramWrites : List (Nat × witness.PhysLoc × Val))
        (hPLen : paramWrites.length = blk.params.val.length),
        (∀ k (hk : k < paramWrites.length),
          paramWrites[k].1 = (blk.params.val[k]'(hPLen ▸ hk)).val) →
        (∀ k (hk : k < paramWrites.length),
          witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) →
        ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData Val w blk.instrs.val[k])
        (ssaEnv : SsaEnv Val) (machEnv : MachEnv Val),
        EnvAgreement w (bmem live_in.val[rpo.val[r].val]) ssaEnv machEnv →
        let ssa0 := ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
        let mach0 := machEnv.writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))
        let stEnd := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 mach0
            blk.instrs.val.length le_rfl
        (∀ k (hk : k < blk.instrs.val.length),
          let st := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 mach0 k (Nat.le_of_lt hk)
          (∀ u ∈ usesOf blk.instrs.val[k],
            ∃ l, witnessLoc w u = some l ∧ st.2.read l = st.1 u) ∧
          (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
            let stNext := execPrefix blk (calls.val[rpo.val[r].val]).val stepData ssa0 mach0 (k + 1) hk
            ∀ x, x < f.val_types.val.length → bmem live_in.val[tgt.val] x = true →
              x ∉ defsOf blk.instrs.val[k] →
              ∃ l, witnessLoc w x = some l ∧ stNext.2.read l = st.1 x)) ∧
        (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ stEnd.2.read l = stEnd.1 u) ∧
        (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
          EnvAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2) := by
  have hall : ∀ k < w.assignments.val.length, AssignOK f.val_types.val w t k := by
    have hspec := check_assignments_spec (alloc.vec.Vec.deref f.val_types) w t
    rw [hassign] at hspec
    simpa only [deref_val] using (Aeneas.Std.WP.spec_ok _).mp hspec rfl
  exact regcheck_cfg_sound_of_tab (fun _ _ hl => (witnessLoc_locOK hall hl).1)
    htab hpost hll hnv hinterf hr

end BeamcProofs.Sim.SsaToMach.RegAllocSound
