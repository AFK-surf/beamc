import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Sim.MachToIsa.VerifyRetAddrX86
import BeamcProofs.Sim.F0.CertBridgeAssemble

/-!
# `frame` and `movesJump` of `x86OpFacts_instX86` from the strict check (owner K2)

* `mfIn_instX86`: every selected function sits in `instX86`'s program as L1's Bridge reads it
  (`MfIn`: ops, frame size, saved-CSR mask, StackMap roots), by `instX86`'s definition.
* `frame_instX86`: `FrameOk` at every `FrameEnter` / `FrameExit` (`frameOk_of_strict`).
* `movesJump_instX86`: a jump's target label is not at the jump's address. The strict check puts a
  non-`Label` op strictly between a backward jump and its label (`movesJump_of_strict`); such an op
  has bytes (`MovesEnc`; a frame op's frame is nonzero, `frame_instX86`), and the validated
  addresses are monotone (`encAddr_mono`). A forward jump has bytes itself.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertBridge
open BeamcCore.MachVerify

theorem flocOf_eq_rootAbs (csrs : List Nat) (r : abi.StackMapRoot) :
    flocOf csrs r = rootAbs csrs r := by
  unfold flocOf rootAbs rootRaw
  split
  · cases r.loc_kind <;> simp
  · simp

theorem filterMap_flocOf (csrs : List Nat) :
    List.filterMap (flocOf csrs) = List.filterMap (rootAbs csrs) := by
  funext l; congr 1; funext r; exact flocOf_eq_rootAbs csrs r

/-- Every selected function sits in `instX86`'s program as the Bridge reads it. -/
theorem mfIn_instX86 {st img out w addrs bootRet literals bifOfKey dataAddr} (g : Nat)
    (hg : g < st.mach.functions.val.length) :
    MfIn Arch.x86.csrs (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g
      st.mach.functions.val[g] := by
  have hget : st.mach.functions.val[g]? = some st.mach.functions.val[g] :=
    List.getElem?_eq_getElem hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (st.mach.functions.val.map (·.ops.val))[g]? = _
    rw [List.getElem?_map, hget]; rfl
  · show ((st.mach.functions.val[g]?).map (·.frame_size.val)).getD 0 = _
    rw [hget]; rfl
  · show ((st.mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0 = _
    rw [hget]; rfl
  · intro k rs h
    show machStackRoots Arch.x86.csrs st.mach g k = some rs
    unfold rootsAfterMf at h
    unfold machStackRoots
    rw [hget]
    simp only [Option.bind_eq_bind, Option.bind_some]
    obtain _ | k := k
    · simp at h
    · simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false] at h
      simp only [callSafepoint]
      split at h
      · rename_i g' sp hk
        rw [hk]
        by_cases hmax : sp.val = 2 ^ 32 - 1
        · simp [hmax] at h
        have h4 : ¬ sp.val = 4294967295 := by simpa using hmax
        simp only [hmax, if_false] at h ⊢
        rw [List.getElem?_map] at h
        cases hr : st.mach.functions.val[g].safepoints.val[sp.val]? with
        | none => rw [hr] at h; cases h
        | some row => rw [hr] at h; simp at h; simp [filterMap_flocOf, hr, h, h4]
      · rename_i s sp hk
        rw [hk]
        by_cases hmax : sp.val = 2 ^ 32 - 1
        · simp [hmax] at h
        have h4 : ¬ sp.val = 4294967295 := by simpa using hmax
        simp only [hmax, if_false] at h ⊢
        rw [List.getElem?_map] at h
        cases hr : st.mach.functions.val[g].safepoints.val[sp.val]? with
        | none => rw [hr] at h; cases h
        | some row => rw [hr] at h; simp at h; simp [filterMap_flocOf, hr, h, h4]
      · cases h
  · intro k rs h
    change machStackRoots Arch.x86.csrs st.mach g k = some rs at h
    unfold machStackRoots at h
    rw [hget] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases hsp : callSafepoint st.mach.functions.val[g] k with
    | none => rw [hsp] at h; cases h
    | some sp =>
      rw [hsp] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      by_cases hmax : sp.val = 2 ^ 32 - 1
      · simp [hmax] at h
      simp only [hmax, if_false] at h
      cases hr : st.mach.functions.val[g].safepoints.val[sp.val]? with
      | none => rw [hr] at h; cases h
      | some row =>
        rw [hr] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        cases h
        rw [← filterMap_flocOf]
        exact List.mem_map.mpr ⟨row, List.mem_of_getElem? hr, rfl⟩

theorem funcs_lt_instX86 {st img out w addrs bootRet literals bifOfKey dataAddr} :
    ∀ g ops, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs[g]? = some ops →
      g < st.mach.functions.val.length := by
  intro g ops h
  change (st.mach.functions.val.map (·.ops.val))[g]? = some ops at h
  rw [List.getElem?_map] at h
  cases hg : st.mach.functions.val[g]? with
  | none => rw [hg] at h; cases h
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {ctx : Slice Std.U64}

/-- **`frame` at the instance** from the strict check. -/
theorem frame_instX86 {st img out w addrs bootRet literals bifOfKey dataAddr}
    (h : mach_verify.linear.check_program_strict low .LinuxX86_64 st.mach ctx = .ok (.Ok ())) :
    ∀ f k fr,
      ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.FrameEnter fr) ∨
        (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.FrameExit fr)) →
      FrameOk (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog
        (fun f => (fnMask st.mach f).val) f fr := by
  intro f k fr hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := frameOk_of_strict (target := .LinuxX86_64) h
    (fun g hg => mfIn_instX86 g hg) funcs_lt_instX86 hk
  have hmask : (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.savedCsrMask f =
      (fnMask st.mach f).val := by
    show ((st.mach.functions.val[f]?).map (·.saved_csr_mask.val)).getD 0 = _
    unfold fnMask
    cases st.mach.functions.val[f]? <;> rfl
  rw [hmask] at h3
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **`movesJump` at the instance** from the strict check, the validated layout and `MovesEnc`. -/
theorem movesJump_instX86 {st img out w addrs bootRet literals bifOfKey dataAddr} {reds rets}
    (h : mach_verify.linear.check_program_strict low .LinuxX86_64 st.mach ctx = .ok (.Ok ()))
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (enc : MovesEnc (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog) :
    MovesJump (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog := by
  have hl := certified_layout_same _ _ _ _ hv
  have hw := EncInX86.narrowWit_of_certified hv
  have haddr : ∀ g k, opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g k =
      encAddr out addrs g k := fun g k => by
    rw [instX86_opAddr]; exact Nat.mod_eq_of_lt (encAddr_lt out addrs g k)
  intro f ops k l j hf hk hj
  have hg := funcs_lt_instX86 f ops hf
  have hfg : st.mach.functions.val[f]? = some st.mach.functions.val[f] :=
    List.getElem?_eq_getElem hg
  have hops : ops = st.mach.functions.val[f].ops.val := by
    have := (mfIn_instX86 (st := st) (img := img) (out := out) (w := w) (addrs := addrs)
      (bootRet := bootRet) (literals := literals) (bifOfKey := bifOfKey) (dataAddr := dataAddr) f hg).hops
    rw [hf] at this; exact Option.some.inj this
  have mono : ∀ a b, a ≤ b → b ≤ ops.length → encAddr out addrs f a ≤ encAddr out addrs f b :=
    fun a b hab hb => VerifyLocalX86.encAddr_mono ht hl hw f _ hfg a b hab (hops ▸ hb)
  -- an op with bytes moves the address forward
  have step : ∀ i op, ops[i]? = some op → (∀ l, op ≠ .Label l) →
      encAddr out addrs f i < encAddr out addrs f (i + 1) := by
    intro i op hi hnl
    have hlt : i < ops.length := (List.getElem?_eq_some_iff.mp hi).1
    have hne := enc f ops i op hf hi hnl (by
      rintro fr (rfl | rfl)
      · exact (frame_instX86 (img := img) (out := out) (w := w) (addrs := addrs) (bootRet := bootRet)
          (literals := literals) (bifOfKey := bifOfKey) (dataAddr := dataAddr) h f i fr
          (.inl (by simp [Prog.opAt, hf, hi]))).1
      · exact (frame_instX86 (img := img) (out := out) (w := w) (addrs := addrs) (bootRet := bootRet)
          (literals := literals) (bifOfKey := bifOfKey) (dataAddr := dataAddr) h f i fr
          (.inr (by simp [Prog.opAt, hf, hi]))).1)
    rw [haddr, haddr] at hne
    have := mono i (i + 1) (by omega) (by omega)
    omega
  have hjl : j < ops.length := (List.getElem?_eq_some_iff.mp hj).1
  have hkop : ∃ op, ops[k]? = some op ∧ ∀ l, op ≠ .Label l := by
    rcases hk with hk | ⟨c, hk⟩
    · exact ⟨_, hk, fun _ => by simp⟩
    · exact ⟨_, hk, fun _ => by simp⟩
  obtain ⟨kop, hkop, hknl⟩ := hkop
  have hkl : k < ops.length := (List.getElem?_eq_some_iff.mp hkop).1
  rw [haddr, haddr]
  rcases Nat.lt_trichotomy j k with hjk | rfl | hkj
  · obtain ⟨i, op', hji, hik, hi, hnl⟩ :=
      movesJump_of_strict (target := .LinuxX86_64) h (fun g hg => mfIn_instX86 g hg)
        funcs_lt_instX86 hf hk hj hjk
    have hs := step i op' hi (fun l e => by subst e; simp [CertCheck.isLabel] at hnl)
    have := mono j i (by omega) (by omega)
    have := mono (i + 1) k (by omega) (by omega)
    omega
  · rw [hj] at hkop; cases hkop; exact absurd rfl (hknl l)
  · have hs := step k kop hkop hknl
    have := mono (k + 1) j (by omega) (by omega)
    omega

end BeamcProofs.Top
