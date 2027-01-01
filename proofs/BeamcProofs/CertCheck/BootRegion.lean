import BeamcProofs.CertCheck.BootRun
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.CertCheck.ZonesOf
import BeamcProofs.Sim.MachToIsa.BootEntered

/-!
# Boot: the entry cut's regions lie in zones (`boot_run`'s `hrg`, general)

`entry_regionFacts`: at a function's entry state (`MachEv.EntryInit`, the real `ctx` layout
`abiReal`; boot or tail-call entry) the start state of the entry cut (`EntryStart`: no heap room, no
tag facts) has its known regions in any zones `Zn` the caller chooses whose stack and `ctx` zones
cover the process stack and the real `ctx` words (`entry_regionFacts_zonesOf`: the machine's
`zonesOf` at a boot state, the zones the walk keeps until a collection):

* `stack`: the process stack `[stackLo, stackTop)` (positive widths, premise `hst`). A stack word
  of the checker (`StackWord`: `[SpEntry - min(stack_lo, STACK_GUARD + 16), SpEntry + stack_hi)`)
  lies there: `EntryInit` puts `STACK_GUARD + 16` bytes of reservation below the entry SP
  (`stackLo + stackGuard + 16 ≤ stack_limit ≤ SP`, `stackGuard = STACK_GUARD`) and the
  return-address push above it (`SP + raPush ≤ stackTop`), with the checker's `stack_hi ≤ raPush`
  (`cut_abi`: `stack_hi = 8`, the x86-64 return address; premise `hhi`).
* `ctx`: the real `ctx` words (`CtxReal abiReal`, premise `hcx`). A checker `ctx` offset
  (`ctx_real_offset`) is one of them (`ctx_real_offset_field`).
* `heap` / `alloc`: no fact to place. At the entry no tag fact is known (`tags = []`), so no
  `TermWord`, and the epoch has no room (`room = 0`), so no `HeapWord`.

Premises: `EntryInit` at `abiReal`, the walk's entry pins (`E.spEntry` the entry SP, `E.ctx` the
`ctx` address), `hlo0` / `hhi` from the checker `Abi` at the `cut_abi` call site (#1651c, gap
ENTRY-STACK-WINDOW), and `hra` (`raPush ≤ 8`, a fact about `Arch`, true for both by `decide`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BootRegion

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim.MachEv (CtxReal CtxField)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {World : Type}

/-! ## `ctx_real_offset` names a real `ctx` field -/

theorem named_vals : ∀ z ∈ (Array.make 9#usize [abi.CTX_OFF_SAVED_PC, abi.CTX_OFF_SAVED_SP,
    abi.CTX_OFF_HEAP_TOP, abi.CTX_OFF_HEAP_LIMIT, abi.CTX_OFF_STACK_LIMIT,
    abi.CTX_OFF_REDS_LEFT, abi.CTX_OFF_EXC_CLASS, abi.CTX_OFF_EXC_REASON,
    abi.CTX_OFF_EXC_TRACE] (by rfl)).val,
    (IScalar.cast IScalarTy.I64 z).val = 80 ∨ (IScalar.cast IScalarTy.I64 z).val = 88 ∨
    (IScalar.cast IScalarTy.I64 z).val = 0 ∨ (IScalar.cast IScalarTy.I64 z).val = 8 ∨
    (IScalar.cast IScalarTy.I64 z).val = 16 ∨ (IScalar.cast IScalarTy.I64 z).val = 32 ∨
    (IScalar.cast IScalarTy.I64 z).val = 48 ∨ (IScalar.cast IScalarTy.I64 z).val = 56 ∨
    (IScalar.cast IScalarTy.I64 z).val = 64 := by
  decide +kernel

/-- **A checker `ctx` offset is a real `ctx` field's offset** (`abiReal`). -/
theorem ctx_real_offset_field {k : I64} (h : certcheck_mach.ctx_real_offset k = ok true) :
    ∃ f, CtxReal abiReal f ∧ k.val = (abiReal.ctxOff f : Int) := by
  unfold certcheck_mach.ctx_real_offset at h
  obtain ⟨found, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hf : found = true → k.val = 80 ∨ k.val = 88 ∨ k.val = 0 ∨ k.val = 8 ∨ k.val = 16 ∨
      k.val = 32 ∨ k.val = 48 ∨ k.val = 56 ∨ k.val = 64 := by
    unfold certcheck_mach.ctx_real_offset_loop at hl
    refine loop_success _ (fun x => x.1 = true → k.val = 80 ∨ k.val = 88 ∨ k.val = 0 ∨
        k.val = 8 ∨ k.val = 16 ∨ k.val = 32 ∨ k.val = 48 ∨ k.val = 56 ∨ k.val = 64)
      (fun y => y = true → k.val = 80 ∨ k.val = 88 ∨ k.val = 0 ∨ k.val = 8 ∨ k.val = 16 ∨
        k.val = 32 ∨ k.val = 48 ∨ k.val = 56 ∨ k.val = 64)
      ?_ ?_ _ _ (fun e => by cases e) hl
    · rintro ⟨fd, i⟩ x' inv step
      unfold certcheck_mach.ctx_real_offset_loop.body at step
      obtain ⟨sl, -, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · split at step
        · ok_inj step
        · obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step; subst step
          intro he
          have e3 : i3 = k := of_decide_eq_true he
          subst e3
          change ok _ = ok _ at hi3
          have c3 := Result.ok_injective hi3
          subst c3
          unfold Array.index_usize at hi2
          split at hi2
          · simp at hi2
          · rename_i y hy
            have e2 := Result.ok_injective hi2
            subst e2
            rw [Array.getElem?_Usize_eq] at hy
            exact named_vals _ (List.mem_of_getElem? hy)
      · ok_inj step
    · rintro ⟨fd, i⟩ y inv step
      unfold certcheck_mach.ctx_real_offset_loop.body at step
      obtain ⟨sl, -, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · split at step
        · ok_inj step; rename_i hfd; subst step; exact fun _ => inv hfd
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step
      · ok_inj step; subst step; exact inv
  obtain ⟨x0, hx0, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok _ = ok _ at hx0
  have c0 := Result.ok_injective hx0
  subst c0
  have hx0v : (IScalar.cast .I64 abi.CTX_OFF_X_REGS).val = 104 := by decide +kernel
  split at h
  · rename_i hfd
    rcases hf hfd with e | e | e | e | e | e | e | e | e
    · exact ⟨.savedPc, trivial, by rw [e]; rfl⟩
    · exact ⟨.savedSp, trivial, by rw [e]; rfl⟩
    · exact ⟨.heapTop, trivial, by rw [e]; rfl⟩
    · exact ⟨.heapLimit, trivial, by rw [e]; rfl⟩
    · exact ⟨.stackLimit, trivial, by rw [e]; rfl⟩
    · exact ⟨.redsLeft, trivial, by rw [e]; rfl⟩
    · exact ⟨.excClass, trivial, by rw [e]; rfl⟩
    · exact ⟨.excReason, trivial, by rw [e]; rfl⟩
    · exact ⟨.excTrace, trivial, by rw [e]; rfl⟩
  · split at h
    · rename_i hge
      have hge' : 104 ≤ k.val := by
        have : (IScalar.cast .I64 abi.CTX_OFF_X_REGS).val ≤ k.val := hge
        omega
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i h0
        obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
        change ok _ = ok _ at hi3
        have c3 := Result.ok_injective hi3
        subst c3
        have hcnt : (UScalar.hcast .I64 abi.CTX_X_REG_COUNT).val = 16 := by
          rw [UScalar.hcast_val_eq]; decide +kernel
        ok_inj h
        have hlt : i2.val < 16 := by
          have := of_decide_eq_true h; rw [← hcnt]; exact this
        have hiv : i.val = k.val - 104 := by
          have sp := IScalar.sub_spec (x := k) (y := IScalar.cast .I64 abi.CTX_OFF_X_REGS)
            (by scalar_tac) (by scalar_tac)
          rw [hi, WP.spec_ok] at sp
          rw [sp, hx0v]
        have hmod : i1.val = i.val % 8 := by
          have sp := IScalar.rem_spec i (y := 8#i64) (by decide)
          rw [hi1, WP.spec_ok] at sp
          rw [sp]
          have h8 : (8#i64 : Std.I64).val = 8 := by decide
          rw [h8, Int.tmod_eq_emod_of_nonneg (by omega)]
        have hdiv : i2.val = i.val / 8 := by
          obtain ⟨z, hz, hv⟩ := IScalar.div_spec (x := i) (y := 8#i64) (by decide)
            (fun hc => by have h8 : (8#i64 : Std.I64).val = 8 := by decide
                          rw [h8] at hc; exact absurd hc.2 (by decide))
          have ez := Result.ok_injective (hi2.symm.trans hz); subst ez
          have h8 : (8#i64 : Std.I64).val = 8 := by decide
          rw [hv, h8, Int.tdiv_eq_ediv_of_nonneg (by omega)]
        have h0' : i1.val = 0 := by rw [h0]; rfl
        refine ⟨.xReg (i.val / 8).toNat, show (i.val / 8).toNat < 16 by omega, ?_⟩
        show k.val = ((0x68 + 8 * (i.val / 8).toNat : Nat) : Int)
        omega
      · ok_inj h
    · ok_inj h

/-! ## Empty tag facts name no term word -/

theorem fact_of_nil {xs : Slice (U32 × U64)} {x : U32} {t : U64} (hx : xs.val = [])
    (h : certcheck_mach.fact_of xs x = ok t) : t = core.num.U64.MAX := by
  unfold certcheck_mach.fact_of certcheck_mach.fact_of_loop at h
  refine loop_success _ (fun y => y.2 = core.num.U64.MAX) (fun y => y = core.num.U64.MAX)
    ?_ ?_ _ _ rfl h
  · rintro ⟨i, o⟩ y' - step
    unfold certcheck_mach.fact_of_loop.body at step
    try dsimp only at step
    split at step
    · rename_i hlt; simp [Slice.len, hx] at hlt
    · ok_inj step
  · rintro ⟨i, o⟩ y inv step
    unfold certcheck_mach.fact_of_loop.body at step
    try dsimp only at step
    split at step
    · rename_i hlt; simp [Slice.len, hx] at hlt
    · ok_inj step; subst step; exact inv

theorem not_termWord {b : U32} {k : I64} {w : U8} {st : certcheck_mach.MState}
    (ht : st.tags.val = []) : ¬ Region.TermWord b k w st := by
  rintro ⟨-, -, tag, htag, hbc⟩
  have e := fact_of_nil (xs := alloc.vec.Vec.deref st.tags) (by simpa [alloc.vec.Vec.deref] using ht) htag
  subst e
  rcases hbc with hb | hc
  · unfold Region.boxedTest at hb
    rw [if_neg (by decide +kernel)] at hb
    simp at hb
  · unfold Region.consTest at hc
    rw [if_neg (by decide +kernel)] at hc
    simp at hc

/-! ## The zones -/

/-- A signed offset added to a word, in range. -/
theorem toNat_add_int {x : BitVec 64} {k : I64} (h0 : 0 ≤ (x.toNat : Int) + k.val)
    (h1 : (x.toNat : Int) + k.val < 2 ^ 64) :
    ((x + k.bv).toNat : Int) = x.toNat + k.val := by
  have hv : k.val = k.bv.toInt := rfl
  have hc := BitVec.toInt_eq_toNat_cond k.bv
  have hlt := k.bv.isLt
  have hxl := x.isLt
  rw [BitVec.toNat_add]
  split at hc
  · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; omega
  · have e : x.toNat + k.bv.toNat = (x.toNat + k.bv.toNat - 2 ^ 64) + 2 ^ 64 := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    push_cast [Nat.cast_sub (show 2 ^ 64 ≤ x.toNat + k.bv.toNat by omega)]
    omega

/-- **The entry's regions where a function is entered**, the real `ctx` layout: with SP below the stack's top and at
or above `stack_limit`, itself the guard above `stackLo`, the entry start state's known regions lie in any zones `Zn`
whose stack zone holds the process stack's non-empty ranges and whose `ctx` zone holds every real `ctx` word. No other
frame is read, so it holds at a call as at the boot (`entry_regionFacts`). -/
theorem entry_regionFacts_at {arch : BeamcProofs.Sim.MachEv.Arch} {s : BeamcProofs.Sim.MachEv.State World}
    (hsptop : (s.m.regs arch.spReg).toNat + arch.raPush ≤ s.stackTop.toNat)
    (hguard : s.stackLo.toNat + abiReal.stackGuard + 16 ≤ (BeamcProofs.Sim.MachEv.ctxWord abiReal s .stackLimit).toNat)
    (hlimsp : (BeamcProofs.Sim.MachEv.ctxWord abiReal s .stackLimit).toNat ≤ (s.m.regs arch.spReg).toNat)
    (sep : BeamcProofs.Sim.MachEv.Separated arch abiReal s)
    {Zn : Region.Zones}
    (hst : ∀ a w, 0 < w → s.stackLo.toNat ≤ a → a + w ≤ s.stackTop.toNat → Zn.stack a w)
    (hcx : ∀ f, CtxReal abiReal f →
      Zn.ctx (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat 8)
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (hsp : E.spEntry = s.m.regs arch.spReg) (hctx : E.ctx = s.proc.ctxAddr)
    (hroom : st.room = 0#i64) (htags : st.tags.val = []) (hcs : st.ctx_slots.val = [])
    (hlo0 : 0 ≤ st.stack_lo.val) (hhi : st.stack_hi.val ≤ arch.raPush) (hra : arch.raPush ≤ 8) :
    Region.RegionFacts Zn E ρ st := by
  have hg : abiReal.stackGuard = 18544 := rfl
  refine ⟨?_, ?_, ?_, ?_, Region.cursor_of_nil hcs⟩
  · rintro k w hw ⟨guard, nl, hgd, hn, hk, hs⟩
    have hw8 : w.val < 256 := w.bv.isLt
    obtain ⟨i1, hi1, hg2⟩ := (bind_eq_ok _ _ _).mp hgd
    change ok _ = ok _ at hi1
    have e1 := Result.ok_injective hi1
    have hi1v : i1.val = 18544 := by
      rw [← e1, UScalar.hcast_val_eq]; decide +kernel
    have hgv : guard.val = i1.val + 16 := by
      have proof := IScalar.add_equiv i1 16#i64
      rw [hg2] at proof
      simp only [Result.match.ok] at proof
      scalar_tac
    -- the lower bound: `k ≥ -min(stack_lo, guard) ≥ -guard`
    have hnl : -18560 ≤ nl.val := by
      split at hn
      · obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (IScalar.neg_step st.stack_lo (by scalar_tac))
        have enl : nl = r := Result.ok_injective (hn.symm.trans hr)
        rename_i hlt
        have : st.stack_lo.val < guard.val := hlt
        subst enl; rw [hrv]; omega
      · obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (IScalar.neg_step guard (by scalar_tac))
        have enl : nl = r := Result.ok_injective (hn.symm.trans hr)
        subst enl; rw [hrv]; omega
    have hk' : -18560 ≤ k.val := le_trans hnl hk
    -- the upper bound: `k + w ≤ stack_hi ≤ raPush` (no saturation below `stack_hi`)
    have hwv : (UScalar.hcast .I64 w).val = w.val := by
      rw [UScalar.hcast_val_eq]
      simp only [IScalarTy.I64_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have hsat : k.val + w.val ≤ st.stack_hi.val := by
      have hs' : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val ≤ st.stack_hi.val := hs
      have hk2 : k.val < 2 ^ 63 := by simpa using k.hmax
      have hk3 : -2 ^ 63 ≤ k.val := by simpa using k.hmin
      have e : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val =
          Min.min (2 ^ 63 - 1) (k.val + w.val) := by
        show (BitVec.ofInt _ (Max.max (IScalar.min .I64) (Min.min (IScalar.max .I64)
          (k.val + (UScalar.hcast .I64 w).val)))).toInt = _
        rw [BitVec.toInt_ofInt, IScalar.min_def, IScalar.max_def, hwv]
        simp only [IScalarTy.I64_numBits_eq]
        have e2 : Max.max (-2 ^ (64 - 1)) (Min.min (2 ^ (64 - 1) - 1) (k.val + w.val)) =
            Min.min (2 ^ 63 - 1) (k.val + w.val) := by omega
        rw [e2, Int.bmod_eq_of_le (by omega) (by omega)]
      have hhi2 : st.stack_hi.val < 2 ^ 63 := by simpa using st.stack_hi.hmax
      rw [e] at hs'
      omega
    have hwpos : (0 : Int) < w.val := by exact_mod_cast hw
    have hsl : s.stackLo.toNat + 18544 + 16 ≤ (s.m.regs arch.spReg).toNat := by
      have := hguard; rw [hg] at this; omega
    have htop := s.stackTop.isLt
    have ha := toNat_add_int (x := s.m.regs arch.spReg) (k := k) (by omega) (by omega)
    rw [hsp]
    exact ⟨by omega, hst _ _ hw (by omega) (by omega)⟩
  · intro k hk
    obtain ⟨f, hf, hkf⟩ := ctx_real_offset_field hk
    obtain ⟨hnw, -, -⟩ := sep.2.2.1 f hf
    have hkb : k.bv = BitVec.ofNat 64 (abiReal.ctxOff f) := by
      have hoff : abiReal.ctxOff f < 2 ^ 63 := by
        cases f <;> simp [abiReal, CtxReal] at hf ⊢ <;> omega
      apply BitVec.eq_of_toNat_eq
      have hv : k.val = k.bv.toInt := rfl
      have hc := BitVec.toInt_eq_toNat_cond k.bv
      have hlt := k.bv.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split at hc <;> omega
    rw [hctx, hkb]
    exact ⟨hnw, hcx f hf⟩
  · rintro b k w hw ⟨-, hr, -⟩
    rw [hroom] at hr
    exact absurd hr (by decide)
  · rintro b k w hw ht
    exact absurd ht (not_termWord htags)

/-- **`boot_run`'s `hrg`, general**: at a function's entry state (`EntryInit`). The caller chooses `Zn`
(`entry_regionFacts_zonesOf`: the machine's `zonesOf`, which the walk keeps until a collection and whose heap zone
later tag facts can use). -/
theorem entry_regionFacts {arch : BeamcProofs.Sim.MachEv.Arch} {prog : BeamcProofs.Sim.MachEv.Prog}
    {fn : Nat} {s : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.EntryInit arch abiReal prog fn s)
    {Zn : Region.Zones}
    (hst : ∀ a w, 0 < w → s.stackLo.toNat ≤ a → a + w ≤ s.stackTop.toNat → Zn.stack a w)
    (hcx : ∀ f, CtxReal abiReal f →
      Zn.ctx (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat 8)
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (hsp : E.spEntry = s.m.regs arch.spReg) (hctx : E.ctx = s.proc.ctxAddr)
    (hroom : st.room = 0#i64) (htags : st.tags.val = []) (hcs : st.ctx_slots.val = [])
    (hlo0 : 0 ≤ st.stack_lo.val) (hhi : st.stack_hi.val ≤ arch.raPush) (hra : arch.raPush ≤ 8) :
    Region.RegionFacts Zn E ρ st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsptop, -, hguard, hlimsp, sep⟩ := init
  exact entry_regionFacts_at hsptop hguard hlimsp sep hst hcx hsp hctx hroom htags hcs hlo0 hhi hra

/-- **`hrg` at the machine's zones**: `entry_regionFacts` with `Zn := zonesOf …` at heap top `top`
(`youngLo ≤ top ≤ heap_limit`, e.g. the boot heap register), from the boot state (`Init`, which
also gives `OffSeparated`). -/
theorem entry_regionFacts_zonesOf {arch : BeamcProofs.Sim.MachEv.Arch}
    {prog : BeamcProofs.Sim.MachEv.Prog} {fn : Nat} {s : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init arch abiReal prog fn s) {top : Nat}
    (htop : s.proc.youngLo.toNat ≤ top)
    (htop2 : top ≤ (BeamcProofs.Sim.MachEv.ctxWord abiReal s .heapLimit).toNat)
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (hsp : E.spEntry = s.m.regs arch.spReg) (hctx : E.ctx = s.proc.ctxAddr)
    (hroom : st.room = 0#i64) (htags : st.tags.val = []) (hcs : st.ctx_slots.val = [])
    (hlo0 : 0 ≤ st.stack_lo.val) (hhi : st.stack_hi.val ≤ arch.raPush) (hra : arch.raPush ≤ 8) :
    Region.RegionFacts
      (BeamcProofs.CertCheck.ZonesOf.zonesOf arch abiReal prog s init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 top htop htop2) E ρ st :=
  by
  refine entry_regionFacts init.entry ?_ ?_ hsp hctx hroom htags hcs hlo0 hhi hra
  · intro a w hw hl hu
    exact ⟨hw, hl, hu⟩
  · intro f hf
    exact ⟨by decide, f, hf, le_refl _, le_refl _⟩

/-- **`hrg` at the boot heap register** (gap BOOT-HEAP-TOP): `entry_regionFacts_zonesOf` with the
heap top `top` the heap register. `top ≤ heap_limit` is `Separated`'s first conjunct (from
`Init`); `youngLo ≤ top` is `hyh` (at boot `BootEnteredCore.youngHp`, `boot_youngHp`). -/
theorem entry_regionFacts_heapReg {arch : BeamcProofs.Sim.MachEv.Arch}
    {prog : BeamcProofs.Sim.MachEv.Prog} {fn : Nat} {s : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init arch abiReal prog fn s)
    (hyh : s.proc.youngLo.toNat ≤ (s.m.regs arch.heapReg).toNat)
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (hsp : E.spEntry = s.m.regs arch.spReg) (hctx : E.ctx = s.proc.ctxAddr)
    (hroom : st.room = 0#i64) (htags : st.tags.val = []) (hcs : st.ctx_slots.val = [])
    (hlo0 : 0 ≤ st.stack_lo.val) (hhi : st.stack_hi.val ≤ arch.raPush) (hra : arch.raPush ≤ 8) :
    Region.RegionFacts
      (BeamcProofs.CertCheck.ZonesOf.zonesOf arch abiReal prog s init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (s.m.regs arch.heapReg).toNat hyh
        init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1) E ρ st :=
  entry_regionFacts_zonesOf init hyh init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hsp hctx hroom htags hcs
    hlo0 hhi hra

open BeamcProofs.Spec BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered in
/-- At boot the heap register is `heapV` (`bootView`), so `BootEnteredCore.youngHp` is
`entry_regionFacts_heapReg`'s `hyh`. -/
theorem boot_youngHp {arch : Arch} {abi : Abi} {literals : BeamcProofs.Sim.ConstArea} {ctxV heapV spV : BitVec 64}
    {mem : BeamcProofs.Sim.Memory} {args : List FullVal} {process : Process World} {proc : Proc World}
    {stackLo stackTop : BitVec 64}
    (core : BootEnteredCore arch abi literals ctxV heapV spV mem args process proc stackLo stackTop) :
    (bootView heapV mem proc stackLo stackTop).proc.youngLo.toNat ≤
      ((bootView heapV mem proc stackLo stackTop).m.regs arch.heapReg).toNat :=
  core.youngHp

/-! ## A non-empty stack window (witness) -/

/-- The start state of an entry cut with the `cut_abi` window of a function of frame size 8 (the
F0 sample's `frame_size`, `Top/F0/CompiledData.lean`): `stack_lo = 8 + stack_slack (32)`,
`stack_hi = 8`. -/
def f0EntryState : certcheck_mach.MState where
  regs := alloc.vec.Vec.new _
  flags := ssa_sym.sym.NONE
  mem := alloc.vec.Vec.new _
  epoch := 0#u32
  epoch_regs := alloc.vec.Vec.new _
  stack_lo := 40#i64
  stack_hi := 8#i64
  terms := alloc.vec.Vec.new _
  unboxed := alloc.vec.Vec.new _
  raw := alloc.vec.Vec.new _
  tags := alloc.vec.Vec.new _
  sizes := alloc.vec.Vec.new _
  heap_reg := ssa_sym.sym.NONE
  heap0 := ssa_sym.sym.NONE
  room := 0#i64
  csr_homes := alloc.vec.Vec.new _
  mem_facts := 0#usize
  moved := alloc.vec.Vec.new _
  past := alloc.vec.Vec.new _
  ctx_slots := alloc.vec.Vec.new _
  ctx_rem_bounds := alloc.vec.Vec.new _

/-- **A non-empty stack window** (hand-built state, not a `StartRun` output): with the `cut_abi`
window of F0's 8-byte frame, the state premises of `entry_regionFacts` hold on x86-64
(`stack_hi ≤ Arch.x86.raPush`), and both the frame slot below the entry SP (`-8`) and the pushed
return address above it (`0`, the word `hhi` covers) are checker stack words, so the lemma's stack
clause has members. -/
theorem f0EntryState_witness :
    f0EntryState.room = 0#i64 ∧ f0EntryState.tags.val = [] ∧ 0 ≤ f0EntryState.stack_lo.val ∧
      f0EntryState.stack_hi.val ≤ (BeamcProofs.Sim.MachEv.Arch.x86).raPush ∧
      Region.StackWord (-8)#i64 8#u8 f0EntryState ∧ Region.StackWord 0#i64 8#u8 f0EntryState := by
  have h1 : (UScalar.hcast .I64 mach_verify.cert.STACK_GUARD).val = 18544 := by
    rw [UScalar.hcast_val_eq]; decide +kernel
  obtain ⟨g, hg, hgv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (IScalar.add_spec (x := UScalar.hcast .I64 mach_verify.cert.STACK_GUARD) (y := 16#i64)
      (by scalar_tac) (by scalar_tac))
  have hgv' : g.val = 18560 := by rw [hgv, h1]; rfl
  have hlt : f0EntryState.stack_lo < g := by
    show (40 : Int) < g.val
    omega
  obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (IScalar.neg_step f0EntryState.stack_lo (by show (40 : Int) ≠ _; rw [IScalar.min_def]; simp))
  have hrv' : r.val = -40 := by rw [hrv]; rfl
  have hw : (UScalar.hcast .I64 (8#u8 : U8)).val = 8 := by
    rw [UScalar.hcast_val_eq]; decide +kernel
  have hsat : (core.num.I64.saturating_add (-8)#i64 (UScalar.hcast .I64 (8#u8 : U8))).val = 0 := by
    show (BitVec.ofInt _ (Max.max (IScalar.min .I64) (Min.min (IScalar.max .I64)
      (((-8)#i64 : I64).val + (UScalar.hcast .I64 (8#u8 : U8)).val)))).toInt = _
    rw [BitVec.toInt_ofInt, IScalar.min_def, IScalar.max_def, hw]
    simp only [IScalarTy.I64_numBits_eq]
    have e8 : ((-8)#i64 : I64).val = -8 := by decide
    rw [e8]
    decide
  have hsat0 : (core.num.I64.saturating_add 0#i64 (UScalar.hcast .I64 (8#u8 : U8))).val = 8 := by
    show (BitVec.ofInt _ (Max.max (IScalar.min .I64) (Min.min (IScalar.max .I64)
      ((0#i64 : I64).val + (UScalar.hcast .I64 (8#u8 : U8)).val)))).toInt = _
    rw [BitVec.toInt_ofInt, IScalar.min_def, IScalar.max_def, hw]
    simp only [IScalarTy.I64_numBits_eq]
    have e0 : (0#i64 : I64).val = 0 := by decide
    rw [e0]
    decide
  refine ⟨rfl, rfl, by decide, by show f0EntryState.stack_hi.val ≤ (8 : Nat); decide, ⟨g, r, ?_, ?_, ?_, ?_⟩, ⟨g, r, ?_, ?_, ?_, ?_⟩⟩
  · simp only [lift, bind_ok]; exact hg
  · rw [if_pos hlt]; exact hr
  · show r.val ≤ ((-8)#i64 : I64).val
    rw [hrv']; decide
  · show (core.num.I64.saturating_add (-8)#i64 (UScalar.hcast .I64 (8#u8 : U8))).val ≤
      f0EntryState.stack_hi.val
    rw [hsat]; decide
  · simp only [lift, bind_ok]; exact hg
  · rw [if_pos hlt]; exact hr
  · show r.val ≤ (0#i64 : I64).val
    rw [hrv']; decide
  · show (core.num.I64.saturating_add 0#i64 (UScalar.hcast .I64 (8#u8 : U8))).val ≤
      f0EntryState.stack_hi.val
    rw [hsat0]; decide

end BeamcProofs.CertCheck.BootRegion
