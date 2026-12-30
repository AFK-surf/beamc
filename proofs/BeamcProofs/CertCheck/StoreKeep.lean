import BeamcProofs.CertCheck.BootRegion
import BeamcProofs.CertCheck.GcOpening
import BeamcProofs.RouteB.E2.Framed
import BeamcProofs.Sim.BinsKeep
import BeamcProofs.CertCheck.ApplyWrites
import BeamcProofs.CertCheck.MemLeaf
import BeamcProofs.CertCheck.Walk

section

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

/-- A word of the activation's own frame: `SpEntry + k` with `-18560 ≤ k` and `k + 8 ≤ 0` (the stack
window's floor `STACK_GUARD + 16`, and `writes_outside_frame`: nothing from the entry slot up). -/
def FrameWord (E : WEnv) (a : BitVec 64) : Prop :=
  ∃ k : I64, a = E.spEntry + k.bv ∧ -18560 ≤ k.val ∧ k.val + 8 ≤ 0

/-- Where an accepted store writes: the word at `a` lies in the stack zone, in the activation's own
frame, is a `ctx` x register, lies in the epoch's allocation zone, or is a `MatchCtx` cursor slot. -/
def StoreZone (Zn : Zones) (E : WEnv) (a : BitVec 64) : Prop :=
  (Zn.stack a.toNat 8 ∧ FrameWord E a) ∨
  (∃ i < 16, a = E.ctx + BitVec.ofNat 64 (abiReal.ctxOff (.xReg i))) ∨
  Zn.alloc a.toNat 8 ∨
  Zn.cursor a.toNat 8

/-- The stack window's floor. -/
theorem stackWord_ge {st : certcheck_mach.MState} {k : I64} {w : U8} (h : StackWord k w st) :
    -18560 ≤ k.val := by
  obtain ⟨g, r, hg, hr, hle, -⟩ := h
  have h1 : (UScalar.hcast .I64 mach_verify.cert.STACK_GUARD).val = 18544 := by
    rw [UScalar.hcast_val_eq]; decide +kernel
  have hgv : g.val = 18560 := by
    obtain ⟨g', hge, hgv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (IScalar.add_spec (x := UScalar.hcast .I64 mach_verify.cert.STACK_GUARD) (y := 16#i64)
        (by scalar_tac) (by scalar_tac))
    have e : g' = g := Result.ok_injective (hge.symm.trans (by simpa [lift] using hg))
    rw [← e, hgv, h1]; rfl
  have hle' : r.val ≤ k.val := hle
  by_cases hlt : st.stack_lo < g
  · rw [if_pos hlt] at hr
    have hlt' : st.stack_lo.val < g.val := hlt
    have := BeamcProofs.RouteB.E2.ineg_val hr
    omega
  · rw [if_neg hlt] at hr
    have := BeamcProofs.RouteB.E2.ineg_val hr
    omega

/-- `writes_outside_frame` lets an 8-byte write at `SpEntry + k` through only below the entry slot. -/
theorem inside_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {a an b : U32} {k : I64}
    {w : opt_verify.seg.Write} (hl : w.loc = .Mem an 8#u8)
    (hb : certcheck_mach.base_off ar a = ok (b, k)) (hn : ssa_sym.sym.Arena.get ar b = ok .SpEntry)
    (h : certcheck_mach.writes_outside_frame ar a w = ok false) : k.val + 8 ≤ 0 := by
  unfold certcheck_mach.writes_outside_frame at h
  rw [hl] at h
  try dsimp only at h
  obtain ⟨⟨b', k'⟩, hb', h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hb.symm.trans hb')
  obtain ⟨n, hn', h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hn.symm.trans hn')
  have h' : (do
      let i ← lift (UScalar.hcast .I64 (8#u8 : U8))
      let i1 ← lift (core.num.I64.saturating_add k i)
      ok (decide (i1 > 0#i64)) : Result Bool) = ok false := h
  simp only [lift, bind_ok] at h'
  have h0 := of_decide_eq_false (Result.ok_injective h')
  have h8 : (UScalar.hcast .I64 (8#u8 : U8)).val = 8 := by
    rw [UScalar.hcast_val_eq]; decide +kernel
  have hs := GcOpening.sat_val k (UScalar.hcast .I64 (8#u8 : U8))
  have h0' : ¬ (0 : Int) < (core.num.I64.saturating_add k (UScalar.hcast .I64 (8#u8 : U8))).val := h0
  rw [hs, h8] at h0'
  omega

/-- **An accepted store's word** (`store_region_ok` returned `true` on an 8-byte memory write at
the resolved address `a`; `narrow_mem` refuses every other width). -/
theorem storeZone_of_ok {Zn : Zones} {E : WEnv} {ρ : Nat → BitVec 64}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    (rf : RegionFacts Zn E ρ st) (pv : PathVal (wArena ar) E ρ)
    (val : AddrVal (fun u => ρ u.val) ar) {a an : U32} {w : opt_verify.seg.Write}
    (hl : w.loc = .Mem an 8#u8) (h : certcheck_mach.store_region_ok ar st a w = ok true)
    (out : certcheck_mach.writes_outside_frame ar a w = ok false) :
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
  rcases regionAt_cases hr r0 with ⟨rfl, -, hs⟩ | ⟨rfl, rfl, -, -⟩ | ⟨-, -, ⟨-, ha⟩ | ⟨rfl, -⟩⟩ | ⟨-, -, -, rfl, -⟩
  · obtain ⟨-, z⟩ := rf.stack k 8#u8 h8 hs
    left
    rw [ea, ← ew]
    exact ⟨z, k, rfl, stackWord_ge hs, inside_frame hl hb hn out⟩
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
  · right; right; left
    obtain ⟨-, z⟩ := rf.alloc b k 8#u8 h8 ha
    rw [ea]
    exact z
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h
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
    (cursor : ∀ a w, Zn.cursor a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat)
    (ctx : E.ctx = s.proc.ctxAddr) (sep : Separated arch abiReal s)
    (os : OffSeparated abiReal prog s) (bs : BinsSeparated abiReal s) {a : BitVec 64}
    (h : StoreZone Zn E a) : WordKeeps abiReal prog s a := by
  rcases h with h | ⟨i, hi, rfl⟩ | h | h
  · obtain ⟨lo, hi⟩ := stack _ _ h.1
    exact wordKeeps_stack sep.ctxApart os bs lo hi
  · rw [ctx]
    have real : CtxReal abiReal (.xReg i) := hi
    have n1 := (sep.ctxApart _ real).1
    have n2 := (sep.ctxApart .heapLimit trivial).1
    have n3 := (sep.ctxApart .xExtra trivial).1
    have n4 := (sep.ctxApart .stackLimit trivial).1
    have e1 : abiReal.ctxOff (.xReg i) = 0x68 + 8 * i := rfl
    have e2 : abiReal.ctxOff .heapLimit = 0x08 := rfl
    have e3 : abiReal.ctxOff .xExtra = 0xe8 := rfl
    have e4 : abiReal.ctxOff .stackLimit = 0x10 := rfl
    refine wordKeeps_ctx sep.ctxApart os bs real ?_ ?_ ?_
    · rw [e1, e2] at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
    · rw [e1, e3] at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
    · rw [e1, e4] at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
  · obtain ⟨lo, hi⟩ := alloc _ _ h
    exact wordKeeps_young sep os bs lo hi
  · obtain ⟨lo, hi⟩ := cursor _ _ h
    exact wordKeeps_young sep os bs lo hi

open BeamcProofs.Sim BeamcProofs.Sim.MachEv in
/-- **A word an accepted store writes lies outside `[entry slot, stackTop)`**, byte by byte: the
return addresses and the callers' frames are left alone. -/
theorem low_of_storeZone {arch : Arch} {s : MachEv.State World} {Zn : Zones} {E : WEnv}
    (alloc : ∀ a w, Zn.alloc a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat)
    (cursor : ∀ a w, Zn.cursor a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat)
    (ctx : E.ctx = s.proc.ctxAddr) (sep : Separated arch abiReal s)
    (low : s.stackLo.toNat ≤ E.spEntry.toNat) (big : 2 ^ 31 ≤ s.stackLo.toNat) {a : BitVec 64}
    (h : StoreZone Zn E a) : ∀ i < 8, (a + BitVec.ofNat 64 i).toNat < E.spEntry.toNat ∨
      s.stackTop.toNat ≤ (a + BitVec.ofNat 64 i).toNat := by
  have hs := E.spEntry.isLt
  have ht := s.stackTop.isLt
  have hh := (ctxWord abiReal s .heapLimit).isLt
  have byte : a.toNat + 8 ≤ 2 ^ 64 → ∀ i < 8, (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    intro w i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  intro i hi
  rcases h with ⟨-, k, e, k1, k2⟩ | ⟨j, hj, e⟩ | h | h
  · have ek := BootRegion.toNat_add_int (x := E.spEntry) (k := k) (by omega) (by omega)
    rw [← e] at ek
    have := byte (by omega) i hi
    omega
  · obtain ⟨w, o⟩ := sep.ctxApart (.xReg j) hj
    rw [ctx] at e
    rw [← e] at w o
    have := byte w i hi
    omega
  · obtain ⟨l, u⟩ := alloc _ _ h
    have := byte (by omega) i hi
    rcases sep.2.1 with o | o <;> omega
  · obtain ⟨l, u⟩ := cursor _ _ h
    have := byte (by omega) i hi
    rcases sep.2.1 with o | o <;> omega

end BeamcProofs.CertCheck.StoreKeep

end

section

/-!
# Every accepted memory write passed `store_region_ok` (K2, CUT-P-GUARD)

`ApplyWrites.loop0_spec` keeps what an accepted `apply_writes` says of values and addresses, but not
that each write passed STORE-REGION and C2's `writes_outside_frame`. `stores_ok` adds it: for every write of an accepted step there
is the walk state `(ar2, st2)` at which it was checked, on the way to the loop's result, the address
node `a` it resolved to there, `store_region_ok ar2 st2 a w = ok true` and
`writes_outside_frame ar2 a w = ok false`.
`storeZone_of_storeOk` reads it on the machine: the word the step stores to is a `StoreZone` word.
-/

namespace BeamcProofs.CertCheck.ApplyStores

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok sidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.SsaSym.W (Reads)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- Write `w` was accepted at some state on the way to `c`. -/
def StoreOk (R : Reads) (c : Arena × MState) (w : SegWrite) : Prop :=
  ∃ (ar2 : Arena) (st2 : MState) (a : U32), SStep (ar2, st2) c ∧
    ((certcheck_mach.store_region_ok ar2 st2 a w = ok true ∧
      certcheck_mach.writes_outside_frame ar2 a w = ok false) ∨
     ∃ v, certcheck_mach.cursor_write_ok ar2 st2 a v w = ok true) ∧
    (∀ an wd, w.loc = .Mem an wd → Good R ar2 st2 an a)

theorem StoreOk.mono {R : Reads} {c c' : Arena × MState} {w : SegWrite} (h : StoreOk R c w)
    (s : SStep c c') : StoreOk R c' w := by
  obtain ⟨ar2, st2, a, h1, h2, h3⟩ := h
  exact ⟨ar2, st2, a, sstep_trans _ _ _ h1 s, h2, h3⟩

/-- An accepted `cursor_write_ok` 8-byte write lands in `Zn.cursor`. -/
private theorem cursorZone_of_ok {Zn : BeamcProofs.CertCheck.Region.Zones} {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {ar : Arena} {st : MState}
    (rf : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st)
    (val : BeamcProofs.CertCheck.MemReadSem.AddrVal (fun u => ρ u.val) ar)
    {a v an : U32} {w : SegWrite} (hl : w.loc = .Mem an 8#u8)
    (h : certcheck_mach.cursor_write_ok ar st a v w = ok true) :
    Zn.cursor (ρ a.val).toNat 8 := by
  unfold certcheck_mach.cursor_write_ok at h
  rw [hl] at h
  dsimp only at h
  rw [if_neg (by decide)] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by decide)
  · rename_i hne
    have hir : i = certcheck_mach.RG_CURSOR := by
      by_contra hc
      exact hne (by simpa [bne_iff_ne] using hc)
    subst hir
    rw [BeamcProofs.CertCheck.Region.region_of_eq] at hi
    obtain ⟨⟨b, k⟩, hb, hi⟩ := (bind_eq_ok _ _ _).mp hi
    obtain ⟨n, -, hi⟩ := (bind_eq_ok _ _ _).mp hi
    have hc := BeamcProofs.CertCheck.Region.regionAt_cases hi (by
      simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_NONE])
    rcases hc with ⟨-, r, -⟩ | ⟨-, r, -⟩ | ⟨-, -, ⟨r, -⟩ | ⟨r, -⟩⟩ | ⟨-, -, -, -, hcur⟩
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_STACK])
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_CTX])
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_ALLOC])
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_HEAP])
    · have ea : ρ a.val = ρ b.val + k.bv :=
        BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ u.val) val hb
      obtain ⟨-, z⟩ := rf.cursor b k 8#u8 (by decide) hcur
      rwa [ea]

set_option maxHeartbeats 3000000 in
/-- **Every write of an accepted loop 0 passed STORE-REGION.** -/
theorem stores_ok (R : Reads) {ar : Arena} {st : MState} {ws : Slice SegWrite}
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) (acc : y.2.2.2.2 = true) :
    ∀ k (hk : k < ws.val.length), StoreOk R (y.1, y.2.1) ws.val[k] := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine (BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      x.2.1.ctx_slots = st.ctx_slots ∧
      (x.2.2.2.2.1 = true → ∀ k (_ : k < x.2.2.2.2.2.val) (hw : k < ws.val.length),
        StoreOk R (x.1, x.2.1) ws.val[k]))
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      y.2.2.2.2 = true → ∀ k (hk : k < ws.val.length), StoreOk R (y.1, y.2.1) ws.val[k])
    ?cont ?done _ _ ⟨rfl, fun _ k hk => absurd hk (by simp)⟩ h) acc
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨_, inv⟩ hb
    dsimp only at inv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · rw [if_neg hok] at hb; okc hb
        exact fun e => absurd e (by simpa using hok)
    · rw [if_neg hlt] at hb; okc hb
      have hi : ws.val.length ≤ i.val := by
        have : ¬ i.val < ws.val.length := by simpa [Slice.len] using hlt
        omega
      exact fun e k hk => inv e k (by omega) hk
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hcsC, inv⟩ hb
    dsimp only at inv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := writeVal R hv
        obtain ⟨s2, ga⟩ := writeAddr R ha
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        have hst : ar3 = ar2 ∧ st3 = st2 ∧ (ok2 = true →
            a ≠ ssa_sym.sym.NONE ∧
              ((certcheck_mach.store_region_ok ar2 st2 a ws.val[i.val] = ok true ∧
                certcheck_mach.writes_outside_frame ar2 a ws.val[i.val] = ok false) ∨
               certcheck_mach.cursor_write_ok ar2 st2 a v ws.val[i.val] = ok true)) := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
            · rename_i han
              obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl, fun e => by cases e⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl, fun e => by cases e⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨b4, hb4, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1
                  refine ⟨rfl, rfl, fun e => ?_⟩
                  subst e
                  split at hb4
                  · okc hb4
                  · obtain ⟨b5, h5, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                    cases b5 with
                    | true =>
                      simp only [↓reduceIte] at hb4
                      obtain ⟨b6, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                      split at hb4
                      · obtain ⟨b7, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                        split at hb4
                        · okc hb4
                        · obtain ⟨b8, h8, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                          cases b8 with
                          | true =>
                            simp only [↓reduceIte] at hb4
                            okc hb4
                          | false => exact ⟨han, .inl ⟨h5, h8⟩⟩
                      · okc hb4
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                      obtain ⟨b6, hb6, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                      cases b6 with
                      | true => exact ⟨han, .inr hb6⟩
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                        okc hb4
        obtain ⟨e3, e4, reg⟩ := hst
        subst ar3 st3
        have hcs2 : st2.ctx_slots = st.ctx_slots := by
          have e2 := s2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have e1 := s1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact e2.trans (e1.trans hcsC)
        refine ⟨hcs2, ?_⟩
        dsimp only
        intro acc2 k hk hkw
        by_cases hki : k = i.val
        · subst hki
          exact ⟨ar2, st2, a, sstep_refl _,
            (reg acc2).2.elim .inl (fun hc => .inr ⟨v, hc⟩),
            fun an wd hl => ga an wd hl (reg acc2).1⟩
        · exact (inv hok k (by omega) hkw).mono (sstep_trans _ _ _ s1 s2)
      · rw [if_neg hok] at hb; okc hb
    · rw [if_neg hlt] at hb; okc hb

/-- **The word an accepted write stores to** (`evalC` of the segment's address node, the machine's
address by E2) is a `StoreZone` word, for a coherent valuation of the state after loop 0. -/
theorem storeZone_of_storeOk {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {c : Arena × MState} {w : SegWrite} (h : StoreOk R c w) {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R c.1 c.2 E ρ φ) {an : U32}
    (hl : w.loc = .Mem an 8#u8) (mt : MachTree (wArena c.1) an.val)
    (nf : isFlagsLeaf ((wArena c.1)[an.val]?) = false) :
    StoreKeep.StoreZone Zn E (BeamcProofs.CertCheck.EvalStable.evalC (wArena c.1) E ρ R an.val) := by
  obtain ⟨ar2, st2, a, hs, okh, good⟩ := h
  have h2 : Coh Zn R ar2 st2 E ρ φ := Coh.back (a := (ar2, st2)) hs.1 hc
  have g := (good_mono R ar2 st2 c.1 c.2 an a hs.1 (good an _ hl)).2 mt E ρ φ hc
  unfold GoodV at g
  rw [nf] at g
  simp only [Bool.false_eq_true, ↓reduceIte] at g
  rw [← g]
  rcases okh with ⟨reg, out⟩ | ⟨v, hcok⟩
  · exact StoreKeep.storeZone_of_ok h2.region h2.pv
      (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) h2.pv) hl reg out
  · exact .inr (.inr (.inr (cursorZone_of_ok h2.region
      (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) h2.pv) hl hcok)))

set_option maxHeartbeats 1000000 in
/-- **Every memory write of an accepted segment step goes to a `StoreZone` word**: from a coherent
walk state, for the word `v` the machine writes to (`Writes`, what E2 gives of the address node:
`SegprodSound.addr_writes`) under the step's own extension of the valuation, whose `ctx` and entry
SP are the old ones. -/
theorem storeZone_of_segStep {Zn : BeamcProofs.CertCheck.Region.Zones} (R R' : Reads)
    {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite} {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (eff : StepEffect (wArena ar) E R R' ws.val)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena ar) ws)
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar) ws.val →
      BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar) E ρ ∧
        BeamcProofs.CertCheck.TermCmpSubst.CmpAt E.cmpMem R st)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar') (opq : BeamcProofs.CertCheck.Extend.OpqFree E)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar'))
    {k : Nat} (hk : k < ws.val.length) {an : U32} (hl : ws.val[k].loc = .Mem an 8#u8)
    {v : BitVec 64}
    (word : ∀ E' ρ', PathVal (wArena ar') E' ρ' → E'.spEntry = E.spEntry → E'.ctx = E.ctx →
      evalW (wArena ar') E' ρ' R (an.val + 1) an.val = v) :
    StoreKeep.StoreZone Zn E v := by
  obtain ⟨mtv, nfv, mta, nfr⟩ := swf
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨E', ρ', φ', ⟨-, -, -, -, -, -, keeps, -⟩, st1, vals, addrs, h0, coh1⟩ :=
    SegStep.segStep_full R R' hc ba bm rb h eff mtv cmp nfv mta nfr wf fu opq no sm nnv
  have fr : E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx := ⟨keeps.2.2.1, keeps.2.2.2.1⟩
  have ok1 := stores_ok R h0 rfl k hk
  have pre : wArena ar <+: wArena ar' := wArena_prefix (loop0_sstep R h0).1.1.1
  obtain ⟨mt, nf⟩ := mta k hk an _ hl
  have hnl : an.val < (wArena ar).length := by
    cases mt with | mk hw _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hw).1
  have nf' : isFlagsLeaf ((wArena ar')[an.val]?) = false := by
    rw [BeamcProofs.CertCheck.EvalStable.prefix_getElem? pre (List.getElem?_eq_getElem hnl)]
    rw [List.getElem?_eq_getElem hnl] at nf; exact nf
  have z := storeZone_of_storeOk ok1 coh1 hl (MachTree.mono pre mt) nf'
  have e : BeamcProofs.CertCheck.EvalStable.evalC (wArena ar') E' ρ' R an.val = v :=
    word E' ρ' coh1.pv fr.1 fr.2
  rw [e] at z
  unfold StoreKeep.StoreZone StoreKeep.FrameWord at z ⊢
  rw [fr.1, fr.2] at z
  exact z

end BeamcProofs.CertCheck.ApplyStores

end
