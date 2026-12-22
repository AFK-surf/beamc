import BeamcProofs.CertCheck.ShapeOps
import BeamcProofs.CertCheck.StructProg

/-!
# CUT-STRUCT-UNCHECKED: register roots are saved registers (reason 115, V1b)

`reg_roots_saved` accepting: every `PhysReg` root of every StackMap row names, by its index among the
CSRs, a register of the function's saved-CSR mask (`ShapeAcc.regRoot`). So a register the program's
StackMap reads is one the function saves (`ShapeAcc.regs`, what CUT-P-CALLEE takes, P1).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.ShapeOps

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result ControlFlow
open BeamcProofs.CertCheck.StructFacts

theorem ne_physReg_ok {k : abi.GcLocKind} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      BeamcCore.CertCheck.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind k .PhysReg = ok b)
    (hk : k = .PhysReg) : b = false := by
  subst hk
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    BeamcCore.CertCheck.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind.eq] at h
  first | exact h | exact h.symm | simpa using h

/-- 115 at one root. -/
theorem reg_root_saved_ok {r : abi.StackMapRoot} {mask : U8}
    (h : BeamcCore.CertCheck.mach_verify.cert.reg_root_saved r mask = ok true)
    (hk : r.loc_kind = .PhysReg) :
    0 ≤ r.reg_or_slot.val ∧ r.reg_or_slot.val < 8 ∧ mask.val.testBit r.reg_or_slot.val.toNat = true := by
  unfold BeamcCore.CertCheck.mach_verify.cert.reg_root_saved at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  obtain rfl := ne_physReg_ok hb hk
  rw [if_neg (by decide)] at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨h0, h⟩
  · simp at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨h8, h⟩
  · simp at h
  have h0' : 0 ≤ r.reg_or_slot.val := by
    have : ¬ r.reg_or_slot.val < (0#i16 : I16).val := h0
    simpa using this
  have h8' : r.reg_or_slot.val < 8 := by
    have : ¬ (8#i16 : I16).val ≤ r.reg_or_slot.val := h8
    simpa using this
  simp only [lift, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hiv : (IScalar.hcast .U32 r.reg_or_slot : U32).val = r.reg_or_slot.val.toNat := by
    rw [IScalar.hcast_val_eq]
    rw [Int.emod_eq_of_lt h0' (by simp; omega)]
  have hsh : i1.val = mask.val >>> r.reg_or_slot.val.toNat := by
    have := UScalar.ShiftRight_spec mask (IScalar.hcast .U32 r.reg_or_slot : U32)
      (by rw [hiv]; simp; omega)
    obtain ⟨v, hv, hvp⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp this
    rw [hv] at hi1
    cases Result.ok_injective hi1
    rw [hvp.1, hiv]
  have hone : i1 &&& 1#u8 = 1#u8 := of_decide_eq_true (Result.ok_injective h)
  have hv := congrArg UScalar.val hone
  rw [UScalar.val_and, hsh] at hv
  refine ⟨h0', h8', ?_⟩
  have h1 : ((1#u8 : U8)).val = 1 := rfl
  rw [h1, Nat.and_one_is_mod] at hv
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  exact decide_eq_true hv

/-- The inner loop: every root of one row. -/
theorem row_roots_ok {mask : U8} {rs : alloc.vec.Vec abi.StackMapRoot} {ok1 : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0_loop0 mask ok1 rs 0#usize = ok true) :
    ok1 = true ∧ ∀ r ∈ rs.val, BeamcCore.CertCheck.mach_verify.cert.reg_root_saved r mask = ok true := by
  unfold BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0_loop0 at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun s : Bool × Usize => s.1 = true → ok1 = true ∧ ∀ q (hq : q < rs.val.length), q < s.2.val →
      BeamcCore.CertCheck.mach_verify.cert.reg_root_saved rs.val[q] mask = ok true)
    (fun r => r = true → ok1 = true ∧ ∀ q (hq : q < rs.val.length),
      BeamcCore.CertCheck.mach_verify.cert.reg_root_saved rs.val[q] mask = ok true)
    ?_ ?_ (ok1, 0#usize) true (fun e => ⟨e, fun _ _ hq => absurd hq (by simp)⟩) h rfl
  · refine ⟨key.1, fun r hr => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hr
    exact key.2 q hq
  · rintro ⟨o, j⟩ ⟨o', j'⟩ hI hs ht
    replace hs : BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0_loop0.body mask rs o j =
      ok (cont (o', j')) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0_loop0.body at hs
    dsimp only at hs hI ht ⊢
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨smr, hsm, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hj, hv⟩ := vec_index_ok hsm
    obtain ⟨b, hb, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨o2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨j1, hj1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    obtain ⟨rfl, h1⟩ := gate ho ht
    obtain ⟨g1, g2⟩ := hI h1
    refine ⟨g1, fun q hq hqj => ?_⟩
    rw [add_one_ok hj1] at hqj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hqj with lt | e
    · exact g2 q hq lt
    · subst e; rw [← hv]; exact hb
  · rintro ⟨o, j⟩ r hI hd ht
    replace hd : BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0_loop0.body mask rs o j =
      ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0_loop0.body at hd
    dsimp only at hd hI
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      obtain ⟨g1, g2⟩ := hI ht
      have : rs.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hge
      exact ⟨g1, fun q hq => g2 q hq (by omega)⟩

/-- **115**: every `PhysReg` root of every row names a saved CSR. -/
theorem ShapeAcc.regRoot {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x) :
    ∀ s ∈ x.mf.safepoints.val, ∀ r ∈ s.roots.val, r.loc_kind = .PhysReg →
      0 ≤ r.reg_or_slot.val ∧ r.reg_or_slot.val < 8 ∧
        x.mf.saved_csr_mask.val.testBit r.reg_or_slot.val.toNat = true := by
  have hall := scan (n := x.mf.safepoints.val.length)
    (Good := fun q => ∀ s, x.mf.safepoints.val[q]? = some s → ∀ r ∈ s.roots.val,
      BeamcCore.CertCheck.mach_verify.cert.reg_root_saved r x.mf.saved_csr_mask = ok true)
    ?_ ?_ a.regRoots
  · intro s hs r hr hk
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hs
    exact reg_root_saved_ok (hall q hq _ (List.getElem?_eq_getElem hq) r hr) hk
  · intro q ok1 q' ok' hs
    replace hs : BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0.body x.mf q ok1 =
      ok (cont (q', ok')) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨ms, hms, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hq, hv⟩ := vec_index_ok hms
    obtain ⟨ok2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    subst ht
    obtain ⟨h1, h2⟩ := row_roots_ok ho
    refine ⟨h1, fun s hsq => ?_⟩
    rw [List.getElem?_eq_getElem hq] at hsq
    rw [← Option.some.inj hsq, ← hv]; exact h2
  · intro q ok1 r hd
    replace hd : BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0.body x.mf q ok1 = ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved_loop0.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      exact ⟨rfl, by simpa [alloc.vec.Vec.len] using hge⟩

/-! ## On the program -/

theorem mem_savedCsrs : ∀ {rs : List Nat} {mask i r : Nat}, rs[i]? = some r → mask.testBit i = true →
    r ∈ savedCsrs rs mask
  | [], _, i, _, h, _ => by simp at h
  | c :: rs, mask, 0, r, h, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.testBit_zero] at hb
    have : mask % 2 = 1 := by simpa using hb
    simp [savedCsrs, this]
  | c :: rs, mask, i + 1, r, h, hb => by
    simp only [List.getElem?_cons_succ] at h
    rw [Nat.testBit_succ] at hb
    unfold savedCsrs
    exact List.mem_append_right _ (mem_savedCsrs h hb)

/-- **A register root is saved** by the function that has it (P1's `FrameCert.regs`). -/
theorem ShapeAcc.regs {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {P : Prog} {g : Nat} (hin : MfIn Arch.x86.csrs P g x.mf) {k : Nat} {rs : List FLoc}
    (hk : P.stackRoots g k = some rs) {r : Nat} (hr : FLoc.reg r ∈ rs) : r ∈ P.saved Arch.x86 g := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hin.rootsFrom k rs hk)
  obtain ⟨root, hroot, he⟩ := List.mem_filterMap.mp hr
  -- the root is a `PhysReg` whose index names `r`
  obtain ⟨i, hraw, hi⟩ : ∃ i, rootRaw root = some (.reg i) ∧ Arch.x86.csrs[i]? = some r := by
    unfold rootAbs at he
    split at he
    · rename_i i hi
      refine ⟨i, hi, ?_⟩
      cases hc : Arch.x86.csrs[i]? with
      | none => rw [hc] at he; simp at he
      | some c =>
        rw [hc] at he
        simp only [Option.map_some, Option.some.injEq, FLoc.reg.injEq] at he
        rw [he]
    · rename_i hno
      exact absurd he (hno r)
  have hkind : root.loc_kind = .PhysReg ∧ root.reg_or_slot.val.toNat = i := by
    unfold rootRaw at hraw
    split at hraw
    · split at hraw <;> rename_i hq <;> simp at hraw
      exact ⟨hq, hraw⟩
    · simp at hraw
  obtain ⟨_, _, hb⟩ := a.regRoot s hs root hroot hkind.1
  rw [hkind.2] at hb
  unfold Prog.saved
  rw [hin.mask]
  exact mem_savedCsrs hi hb

end BeamcProofs.CertCheck.ShapeOps
