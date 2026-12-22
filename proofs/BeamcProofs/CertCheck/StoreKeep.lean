import BeamcProofs.CertCheck.BootRegion
import BeamcProofs.Sim.BinsKeep

/-!
# STORE-REGION on the machine: an accepted store writes only bytes that may be written (K2)

`certcheck_mach::store_region_ok` (called by `apply_writes` for every write) accepts a memory
write only in the stack region, at a `ctx` x register, or in this epoch's allocation. This file
reads that acceptance on the machine:

* `storeZone_of_ok`: under the walk's valuation the written word lies in the stack zone, is a
  `ctx` x register, or lies in the allocation zone (`StoreZone`);
* `wordKeeps_of_storeZone`: with the zones inside the machine's own regions, such a word may be written (`MachEv.WordKeeps`): it touches no word outside the young generation, no
  off-heap binary, neither the heap limit nor the `x_extra` pointer.

It is the local-store clause of `MachEv.StepWritesKeep`, the premise of `MachEv.reach_mem`, which
gives `InMem` on a CUT run (CUT-P-GUARD). No checker rule is added.

The zones' inclusions are what `ZonesIn` gives (owner V2; a field of `InvBody` / `CutContract`, LV).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.StoreKeep

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.MemReadSem (AddrVal base_off_sound get_ok)
open BeamcProofs.CertCheck.Region
open BeamcProofs.Sim.MachEv (CtxReal)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {World : Type}

/-! ## The checker side -/

/-- `ctx_x_reg_offset` accepts exactly the offsets of the `ctx` x registers. -/
theorem ctx_x_reg_offset_val {k : I64} (h : certcheck_mach.ctx_x_reg_offset k = ok true) :
    ∃ i < 16, k.val = ((abiReal.ctxOff (.xReg i) : Nat) : Int) := by
  unfold certcheck_mach.ctx_x_reg_offset at h
  obtain ⟨x0, hx0, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok _ = ok _ at hx0
  have c0 := Result.ok_injective hx0
  subst c0
  have hx0v : (IScalar.cast .I64 abi.CTX_OFF_X_REGS).val = 104 := by decide +kernel
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i hge
  have hge' : 104 ≤ k.val := by
    have : (IScalar.cast .I64 abi.CTX_OFF_X_REGS).val ≤ k.val := hge
    omega
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i h0
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok _ = ok _ at hi3
  have c3 := Result.ok_injective hi3
  subst c3
  have hcnt : (UScalar.hcast .I64 abi.CTX_X_REG_COUNT).val = 16 := by
    rw [UScalar.hcast_val_eq]; decide +kernel
  have hlt : i2.val < 16 := by
    have := of_decide_eq_true (Result.ok_injective h); rw [← hcnt]; exact this
  have h8 : (8#i64 : Std.I64).val = 8 := by decide
  have hiv : i.val = k.val - 104 := by
    have sp := IScalar.sub_spec (x := k) (y := IScalar.cast .I64 abi.CTX_OFF_X_REGS)
      (by scalar_tac) (by scalar_tac)
    rw [hi, WP.spec_ok] at sp
    rw [sp, hx0v]
  have hmod : i1.val = i.val % 8 := by
    have sp := IScalar.rem_spec i (y := 8#i64) (by decide)
    rw [hi1, WP.spec_ok] at sp
    rw [sp, h8, Int.tmod_eq_emod_of_nonneg (by omega)]
  have hdiv : i2.val = i.val / 8 := by
    obtain ⟨z, hz, hv⟩ := IScalar.div_spec (x := i) (y := 8#i64) (by decide)
      (fun hc => by rw [h8] at hc; exact absurd hc.2 (by decide))
    have ez := Result.ok_injective (hi2.symm.trans hz); subst ez
    rw [hv, h8, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have h0' : i1.val = 0 := by rw [h0]; rfl
  refine ⟨(i.val / 8).toNat, by omega, ?_⟩
  show k.val = ((0x68 + 8 * (i.val / 8).toNat : Nat) : Int)
  omega

/-- Where an accepted store writes: the word at `a` lies in the stack zone, is a `ctx` x register,
or lies in the epoch's allocation zone. -/
def StoreZone (Zn : Zones) (E : WEnv) (a : BitVec 64) : Prop :=
  Zn.stack a.toNat 8 ∨
  (∃ i < 16, a = E.ctx + BitVec.ofNat 64 (abiReal.ctxOff (.xReg i))) ∨
  Zn.alloc a.toNat 8

/-- **An accepted store's word** (`store_region_ok` returned `true` on an 8-byte memory write at
the resolved address `a`; `narrow_mem` refuses every other width). -/
theorem storeZone_of_ok {Zn : Zones} {E : WEnv} {ρ : Nat → BitVec 64}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    (rf : RegionFacts Zn E ρ st) (pv : PathVal (wArena ar) E ρ)
    (val : AddrVal (fun u => ρ u.val) ar) {a an : U32} {w : opt_verify.seg.Write}
    (hl : w.loc = .Mem an 8#u8) (h : certcheck_mach.store_region_ok ar st a w = ok true) :
    StoreZone Zn E (ρ a.val) := by
  unfold certcheck_mach.store_region_ok at h
  rw [hl] at h
  dsimp only at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [region_of_eq] at hr
  obtain ⟨⟨b, k⟩, hb, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨n, hn, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have ea : ρ a.val = ρ b.val + k.bv := base_off_sound (ρ := fun u => ρ u.val) val hb
  have ew := baseWord_eq pv (get_ok hn)
  have h8 : 0 < (8#u8 : U8).val := by decide
  have v8 : (8#u8 : U8).val = 8 := rfl
  by_cases r0 : r = certcheck_mach.RG_NONE
  · subst r0
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h
  rcases regionAt_cases hr r0 with ⟨rfl, -, hs⟩ | ⟨rfl, rfl, -, -⟩ | ⟨-, -, ⟨-, ha⟩ | ⟨rfl, -⟩⟩
  · obtain ⟨-, z⟩ := rf.stack k 8#u8 h8 hs
    left
    rw [ea, ← ew]
    exact z
  · right; left
    rw [if_neg (by decide +kernel), if_pos rfl] at h
    obtain ⟨⟨b', k'⟩, hb', h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective (hb.symm.trans hb')
    obtain ⟨i, hi, hk⟩ := ctx_x_reg_offset_val h
    refine ⟨i, hi, ?_⟩
    rw [ea, ← ew]
    show E.ctx + k.bv = _
    congr 1
    apply BitVec.eq_of_toInt_eq
    have e : k.bv.toInt = k.val := rfl
    have x : abiReal.ctxOff (.xReg i) = 0x68 + 8 * i := rfl
    rw [e, hk, x, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · right; right
    obtain ⟨-, z⟩ := rf.alloc b k 8#u8 h8 ha
    rw [ea]
    exact z
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h

/-! ## The machine side -/

open BeamcProofs.Sim BeamcProofs.Sim.MachEv in
/-- **A word an accepted store writes may be written.** -/
theorem wordKeeps_of_storeZone {arch : Arch} {prog : Prog} {s : MachEv.State World} {Zn : Zones}
    {E : WEnv}
    (stack : ∀ a w, Zn.stack a w → s.stackLo.toNat ≤ a ∧ a + w ≤ s.stackTop.toNat)
    (alloc : ∀ a w, Zn.alloc a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat)
    (ctx : E.ctx = s.proc.ctxAddr) (sep : Separated arch abiReal s)
    (os : OffSeparated abiReal prog s) (bs : BinsSeparated abiReal s) {a : BitVec 64}
    (h : StoreZone Zn E a) : WordKeeps abiReal prog s a := by
  rcases h with h | ⟨i, hi, rfl⟩ | h
  · obtain ⟨lo, hi⟩ := stack _ _ h
    exact wordKeeps_stack sep.ctxApart os bs lo hi
  · rw [ctx]
    have real : CtxReal abiReal (.xReg i) := hi
    have n1 := (sep.ctxApart _ real).1
    have n2 := (sep.ctxApart .heapLimit trivial).1
    have n3 := (sep.ctxApart .xExtra trivial).1
    have e1 : abiReal.ctxOff (.xReg i) = 0x68 + 8 * i := rfl
    have e2 : abiReal.ctxOff .heapLimit = 0x08 := rfl
    have e3 : abiReal.ctxOff .xExtra = 0xe8 := rfl
    refine wordKeeps_ctx sep.ctxApart os bs real ?_ ?_
    · rw [e1, e2] at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
    · rw [e1, e3] at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
  · obtain ⟨lo, hi⟩ := alloc _ _ h
    exact wordKeeps_young sep os bs lo hi

end BeamcProofs.CertCheck.StoreKeep
