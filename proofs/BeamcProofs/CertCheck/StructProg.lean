import BeamcProofs.CertCheck.StructFacts
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Sim.F0.CertBridgeFits
import BeamcProofs.Top.NativeDepthPinnedX86

/-!
# CUT-STRUCT-UNCHECKED: the structural facts of a CUT build's selected program (V1b)

`ProgStruct low mach`: every selected function passes `check_func_struct` on x86-64 (what
`check_function_cut` checks first, `CUT_STRUCT`). From it, for a program whose functions are the
selected ones (`ProgIn`):

* the structural facts the native hop reads (LV's `SelFactsX86`), but its parameter bound
  (CUT-NPARAMS) and its heap register (CUT-HEAP-BUMP);
* the static facts the CUT guard reads (K2's `CutStatic` / `RunStatic`, CUT-P-GUARD), but the call
  checks 102 / 103 / 105.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.StructProg

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result ControlFlow
open BeamcProofs.CertCheck.StructFacts
open BeamcProofs.Top (FrameDepth PinnedSafe EffectOp)

/-! ## 62, the cut form -/

/-- What the cut form of 62 says of one op: no configuration register written, and no pinned one but
the heap top. -/
def PinOk (arch : Arch) (op : mach.MachOp) : Prop :=
  writesConfig op = false ∧
    ∀ d, localDst op = some d → pinnedB arch d = false ∨ d = arch.heapReg

theorem pinned_step {x : RFx} {arch : Arch} (ar : ArchRel x.a arch)
    (real : arch = Arch.x86 ∨ arch = Arch.a64) {mo : mach.MachOp} {d : U8} {cfg ok1 ok2 : Bool}
    {ac : RArch} (hd : mach_verify.cert.local_dst mo = ok d)
    (hcfg : mach_verify.cert.writes_config mo = ok cfg)
    (h : (if cfg = true then ok (x.a, false)
      else if (d != mach_verify.cert.NO_REG) = true then do
        let b ← if (d != x.a.heap) = true then do
            let b1 ← mach_verify.cert.pinned x.a d
            if b1 = true then ok false else ok ok1
          else ok ok1
        ok (x.a, b)
      else ok (x.a, ok1)) = ok (ac, ok2)) :
    ac = x.a ∧ (ok2 = true → ok1 = true ∧ PinOk arch mo) := by
  have hc := writes_config_ok hcfg
  have hdd := local_dst_ok hd
  cases cfg with
  | true =>
    rw [if_pos rfl] at h
    cases Result.ok_injective h
    exact ⟨rfl, fun e => by cases e⟩
  | false =>
    rw [if_neg (by decide)] at h
    rcases ite_eq_iff.mp h with ⟨hne, h⟩ | ⟨heq, h⟩
    · obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases Result.ok_injective h
      refine ⟨rfl, fun ht => ?_⟩
      subst ht
      have hs : localDst mo = some d.val := by
        rcases hdd with ⟨e, -⟩ | hs
        · subst e; simp at hne
        · exact hs
      rcases ite_eq_iff.mp hb with ⟨_, hb⟩ | ⟨hh, hb⟩
      · obtain ⟨b1, hp, hb⟩ := bind_ok_iff.mp hb
        have hp' := pinned_ok ar hp
        cases b1 with
        | true => rw [if_pos rfl] at hb; cases Result.ok_injective hb
        | false =>
          rw [if_neg (by decide)] at hb
          refine ⟨Result.ok_injective hb, hc.symm, fun d' hd' => ?_⟩
          rw [hs] at hd'; cases hd'
          exact .inl hp'.symm
      · refine ⟨Result.ok_injective hb, hc.symm, fun d' hd' => ?_⟩
        rw [hs] at hd'; cases hd'
        have e : d = x.a.heap := UScalar.eq_of_val_eq (by simpa using hh)
        exact .inr (by rw [e]; exact ar.heap)
    · cases Result.ok_injective h
      refine ⟨rfl, fun ht => ⟨ht, hc.symm, fun d' hd' => ?_⟩⟩
      have e : d = mach_verify.cert.NO_REG := UScalar.eq_of_val_eq (by simpa using heq)
      rcases hdd with ⟨-, hn⟩ | hs
      · rw [hn] at hd'; cases hd'
      · rw [hs, e, no_reg_val] at hd'; cases hd'
        exact .inl (pinnedB_255 real)

/-- **`pinned_safe_cut` accepting**: `PinOk` at every op. -/
theorem pinned_safe_cut_at {x : RFx} {arch : Arch} (ar : ArchRel x.a arch)
    (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (h : BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut x = ok true) :
    ∀ q (hq : q < x.mf.ops.val.length), PinOk arch x.mf.ops.val[q] := by
  unfold BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut
    BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : RFx × Usize × Bool => s.1 = x ∧
      (s.2.2 = true → ∀ q (hq : q < x.mf.ops.val.length), q < s.2.1.val → PinOk arch x.mf.ops.val[q]))
    (fun r => r = true → ∀ q (hq : q < x.mf.ops.val.length), PinOk arch x.mf.ops.val[q])
    ?_ ?_ (x, 0#usize, true) true ⟨rfl, fun _ q _ h0 => absurd h0 (by simp)⟩ h rfl
  · rintro ⟨fx, k, ok1⟩ ⟨fx', k', ok'⟩ ⟨hx, hI⟩ hb
    dsimp only at hx hI
    subst hx
    replace hb : BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut_loop.body fx k ok1 =
      ok (.cont (fx', k', ok')) := hb
    unfold BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut_loop.body at hb
    rw [StructSlice.local_dst_eq, StructSlice.writes_config_eq, StructSlice.NO_REG_eq,
      StructSlice.pinned_eq] at hb
    try dsimp only at hb
    rcases ite_eq_iff.mp hb with ⟨_, hb⟩ | ⟨_, hb⟩
    swap
    · cases Result.ok_injective hb
    obtain ⟨mo, hmo, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨hk, hmv⟩ := vec_index_ok hmo
    obtain ⟨d, hd, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨cfg, hcfg, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨⟨ac, ok2⟩, ho2, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨k1, hk1, hb⟩ := bind_ok_iff.mp hb
    cases Result.ok_injective hb
    obtain ⟨hac, hgood⟩ := pinned_step ar real hd hcfg ho2
    subst hac
    refine ⟨rfl, fun ht q hq hqk => ?_⟩
    obtain ⟨h1, hg⟩ := hgood ht
    dsimp only at hqk
    rw [add_one_ok hk1] at hqk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hqk with lt | e
    · exact hI h1 q hq lt
    · subst e; rw [← hmv]; exact hg
  · rintro ⟨fx, k, ok1⟩ r ⟨hx, hI⟩ hb
    dsimp only at hx hI
    subst hx
    replace hb : BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut_loop.body fx k ok1 =
      ok (.done r) := hb
    unfold BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut_loop.body at hb
    try dsimp only at hb
    rcases ite_eq_iff.mp hb with ⟨_, hb⟩ | ⟨hge, hb⟩
    · exfalso
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      cases Result.ok_injective hb
    · cases Result.ok_injective hb
      intro ht q hq
      have : fx.mf.ops.val.length ≤ k.val := by simpa [alloc.vec.Vec.len] using hge
      exact hI ht q hq (by omega)

/-! ## The program -/

/-- Every selected function passes `check_func_struct` on x86-64. -/
def ProgStruct (low : BeamcCore.Mach.lower_rt.LowProgram)
    (mach : BeamcCore.Mach.mach.PhysMachProgram) : Prop :=
  ∀ g (_ : g < mach.functions.val.length), ∃ fi : Usize, fi.val = g ∧
    BeamcCore.CertCheck.mach_verify.cert.check_func_struct low fi .LinuxX86_64
      mach.functions.val[g] = ok (.Ok ())

/-- `P`'s functions are `mach`'s, and nothing past them has a frame or a row. -/
structure ProgIn (mach : BeamcCore.Mach.mach.PhysMachProgram) (P : Prog) : Prop where
  mfIn : ∀ g (hg : g < mach.functions.val.length), MfIn Arch.x86.csrs P g mach.functions.val[g]
  funcs : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length
  frame0 : ∀ g, mach.functions.val.length ≤ g → P.frameSize g = 0
  mask0 : ∀ g, mach.functions.val.length ≤ g → P.savedCsrMask g = 0
  roots0 : ∀ g k, mach.functions.val.length ≤ g → P.stackRoots g k = none

theorem savedCsrs_zero : ∀ rs : List Nat, savedCsrs rs 0 = []
  | [] => rfl
  | _ :: rs => by simp [savedCsrs, savedCsrs_zero rs]

section

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach : BeamcCore.Mach.mach.PhysMachProgram}
  {P : Prog}

theorem ProgStruct.acc (h : ProgStruct low mach) {g : Nat} (hg : g < mach.functions.val.length) :
    ∃ x : RFx, StructAcc .LinuxX86_64 mach.functions.val[g] x := by
  obtain ⟨_, _, hc⟩ := h g hg
  exact structAcc_of_ok hc

/-- The record of function `g`, with its cut-only checks (102 to 115). -/
theorem ProgStruct.shape (h : ProgStruct low mach) {g : Nat} (hg : g < mach.functions.val.length) :
    ∃ x : RFx, StructAcc .LinuxX86_64 mach.functions.val[g] x ∧
      BeamcCore.CertCheck.mach_verify.cert.cut_shape_why .LinuxX86_64 (alloc.vec.Vec.len low.functions) x =
        ok 0#u16 := by
  obtain ⟨_, _, hc⟩ := h g hg
  exact structShape_of_ok hc

theorem ProgStruct.acc_some (h : ProgStruct low mach) {g : Nat}
    {f : BeamcCore.Mach.mach.PhysMachFunction} (hf : mach.functions.val[g]? = some f) :
    ∃ x : RFx, StructAcc .LinuxX86_64 f x := by
  obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  exact h.acc hg

/-! ### `SelFactsX86`'s fields -/

theorem ProgStruct.classes (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (op : beamc_core.mach.MachOp),
      mach.functions.val[g]? = some f → f.ops.val[k]? = some op → opClassB op = true := by
  intro g f k op hf hk
  obtain ⟨x, a⟩ := h.acc_some hf
  exact a.opClass rfl hk

theorem ProgStruct.hmask (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some f →
      f.saved_csr_mask.val < 8 := by
  intro g f hf
  obtain ⟨x, a⟩ := h.acc_some hf
  simpa [archOfTarget, Arch.x86] using a.csrMask.1

theorem ProgStruct.csrRows (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some f →
      (∀ s (hs : s < f.safepoints.val.length),
        (f.safepoints.val[s].roots.val.filter isCsrMask).map (·.reg_or_slot.val) =
          (if f.saved_csr_mask.val ≠ 0 then [(f.saved_csr_mask.val : Int)] else [])) ∧
      (f.saved_csr_mask.val ≠ 0 → f.frame_size.val ≠ 0) := by
  intro g f hf
  obtain ⟨x, a⟩ := h.acc_some hf
  exact ⟨a.maskRows, fun nz fz => nz (a.csrMask.2 fz)⟩

theorem ProgStruct.hfr (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (fr : U32),
      mach.functions.val[g]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31 := by
  intro g f k fr hf hop
  obtain ⟨x, a⟩ := h.acc_some hf
  exact (a.frameOp hop).2.1

theorem ProgStruct.hreg (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (op : beamc_core.mach.MachOp),
      mach.functions.val[g]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op :=
  fun _ _ _ _ hf hk he => encodedX86_of_opClass (h.classes _ _ _ _ hf hk) he

theorem ProgStruct.hpreg (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : U8) (l : U32),
      mach.functions.val[g]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16 :=
  fun _ _ _ _ _ hf hk => primDesc_of_opClass (h.classes _ _ _ _ hf hk)

theorem ProgStruct.hleaSym (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : U8) (sym : beamc_core.mach.SymRef),
      mach.functions.val[g]? = some f → f.ops.val[k]? = some (.LeaSym d sym) → d.val < 16 :=
  fun _ _ _ _ _ hf hk => leaSym_of_opClass (h.classes _ _ _ _ hf hk)

/-- 62 at every op of every function. -/
theorem ProgStruct.pinOk (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (op : beamc_core.mach.MachOp),
      mach.functions.val[g]? = some f → f.ops.val[k]? = some op → PinOk Arch.x86 op := by
  intro g f k op hf hk
  obtain ⟨x, a⟩ := h.acc_some hf
  have hall := pinned_safe_cut_at a.ar (archOfTarget_real _) a.pinned
  rw [a.hmf] at hall
  obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact hall k hkl

/-- No `FloatNeg` survives 62. -/
theorem ProgStruct.hfreg (h : ProgStruct low mach) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d s : U8),
      mach.functions.val[g]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val := by
  intro g f k d s hf hk
  have := (h.pinOk _ _ _ _ hf hk).1
  simp [writesConfig] at this

theorem ProgStruct.regLt (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k r, (∃ n, P.opAt g k = some (.CallInd r n)) ∨ P.opAt g k = some (.TailJmpInd r) →
      r.val < 16 := by
  intro g k r hop
  obtain ⟨op, hat, hcase⟩ : ∃ op, P.opAt g k = some op ∧
      ((∃ n, op = .CallInd r n) ∨ op = .TailJmpInd r) := by
    rcases hop with ⟨n, h⟩ | h
    · exact ⟨_, h, .inl ⟨n, rfl⟩⟩
    · exact ⟨_, h, .inr rfl⟩
  obtain ⟨ops, hf, hk⟩ := opAt_ops hat
  have hg := hin.funcs g ops hf
  have e := (hin.mfIn g hg).hops
  rw [hf] at e
  rw [Option.some.inj e] at hk
  exact indReg_of_opClass (h.classes g _ k op (List.getElem?_eq_getElem hg) hk) hcase

theorem ProgStruct.frameFits (h : ProgStruct low mach) (hin : ProgIn mach P) :
    P.FrameFits Arch.x86 := by
  intro g
  rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
  · obtain ⟨x, a⟩ := h.acc hg
    exact a.frameFits (hin.mfIn g hg)
  · exact .inl (hin.frame0 g hg)

/-- **`FrameOk`'s static part** at every frame op of the program. -/
theorem ProgStruct.frameOk (h : ProgStruct low mach) (hin : ProgIn mach P) {g k : Nat} {fr : U32}
    (hk : P.opAt g k = some (.FrameEnter fr) ∨ P.opAt g k = some (.FrameExit fr)) :
    fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧
      8 * (savedCsrs Arch.x86.csrs (P.savedCsrMask g)).length ≤ fr.val ∧
      P.frameSize g = fr.val ∧ fr.val % 8 = 0 := by
  obtain ⟨ops, hf, hop⟩ : ∃ ops, P.funcs[g]? = some ops ∧
      (ops[k]? = some (.FrameEnter fr) ∨ ops[k]? = some (.FrameExit fr)) := by
    rcases hk with e | e
    · obtain ⟨ops, hf, hk⟩ := opAt_ops e; exact ⟨ops, hf, .inl hk⟩
    · obtain ⟨ops, hf, hk⟩ := opAt_ops e; exact ⟨ops, hf, .inr hk⟩
  have hg := hin.funcs g ops hf
  have mi := hin.mfIn g hg
  have e := mi.hops
  rw [hf] at e
  rw [Option.some.inj e] at hop
  obtain ⟨x, a⟩ := h.acc hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := a.frameOp hop
  have hcsrs : x.a.csrs.val.length ≤ 8 := by
    rw [a.csrs_length]; simp [archOfTarget, Arch.x86]
  have hsv := save_bytes_ok a.ar hcsrs mi.mask a.save
  have hle : 8 * (savedCsrs Arch.x86.csrs (P.savedCsrMask g)).length ≤
      saveBytes (archOfTarget .LinuxX86_64) P g :=
    savedCsrs_le_saveBytes (archOfTarget .LinuxX86_64) P g
  exact ⟨h1, h2, by omega, by rw [mi.frame, h4], h5⟩

theorem ProgStruct.movesJump (h : ProgStruct low mach) (hin : ProgIn mach P) {g : Nat}
    {ops : List beamc_core.mach.MachOp} {k j : Nat} {l : U32} (hf : P.funcs[g]? = some ops)
    (hk : ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l))
    (hj : ops[j]? = some (.Label l)) (hjk : j < k) :
    ∃ i op', j < i ∧ i < k ∧ ops[i]? = some op' ∧ isLabel op' = false := by
  have hg := hin.funcs g ops hf
  have e := (hin.mfIn g hg).hops
  rw [hf] at e
  obtain rfl := Option.some.inj e
  obtain ⟨x, a⟩ := h.acc hg
  exact a.movesJump hk hj hjk

/-! ### The CUT guard's static facts -/

/-- 66 on the program. -/
theorem ProgStruct.opClasses (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (k : Nat) (op : beamc_core.mach.MachOp),
      P.funcs[g]? = some ops → ops[k]? = some op → opClassB op = true := by
  intro g ops k op hf hk
  have hg := hin.funcs g ops hf
  have e := (hin.mfIn g hg).hops
  rw [hf] at e
  rw [Option.some.inj e] at hk
  exact h.classes g _ k op (List.getElem?_eq_getElem hg) hk

/-- 55 on the program. -/
theorem ProgStruct.frameAlign (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g, P.frameSize g = 0 ∨ (P.frameSize g + 8) % 16 = 0 := by
  intro g
  rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
  · obtain ⟨x, a⟩ := h.acc hg
    rw [(hin.mfIn g hg).frame]
    exact a.parity
  · exact .inl (hin.frame0 g hg)

/-- 70 on the program. -/
theorem ProgStruct.rootsInFrame (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g, RootsInFrame Arch.x86 P g := by
  intro g
  rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
  · obtain ⟨x, a⟩ := h.acc hg
    exact a.rootsInFrame (hin.mfIn g hg)
  · intro p rs hrs
    rw [hin.roots0 g p hg] at hrs
    cases hrs

/-- 65 on the program: no saved CSR without a frame. -/
theorem ProgStruct.noSave0 (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g, P.frameSize g = 0 → P.saved Arch.x86 g = [] := by
  intro g h0
  have hm : P.savedCsrMask g = 0 := by
    rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
    · obtain ⟨x, a⟩ := h.acc hg
      have mi := hin.mfIn g hg
      rw [mi.mask]
      exact a.csrMask.2 (by rw [← mi.frame]; exact h0)
    · exact hin.mask0 g hg
  unfold Prog.saved
  rw [hm]
  exact savedCsrs_zero _

/-- 62 on the program: no local op writes SP or `ctx`. -/
theorem ProgStruct.pinnedSafe (h : ProgStruct low mach) (hin : ProgIn mach P) :
    PinnedSafe [4, 15] P := by
  intro g ops m m' hf st
  have hg := hin.funcs g ops hf
  have e := (hin.mfIn g hg).hops
  rw [hf] at e
  refine machStep_keeps (P := [4, 15]) (fun k op hk => ?_) st
  rw [Option.some.inj e] at hk
  obtain ⟨h1, h2⟩ := h.pinOk g _ k op (List.getElem?_eq_getElem hg) hk
  refine ⟨h1, fun d hd hm => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases h2 d hd with c | c
  · rcases hm with rfl | rfl <;> simp [pinnedB, Arch.x86] at c
  · rcases hm with rfl | rfl <;> simp [Arch.x86] at c

/-- **61 on the program**, for one table: `FrameDepth`, and what it is at each function (its record
`x`, that of the cut-only checks too, with the checker's first `FrameEnter` `q` and `cold_grow` label
`kc`, those of 102 and 112). -/
theorem ProgStruct.depth (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∃ dep : Nat → Nat → Bool, FrameDepth P dep ∧
      (∀ g (hg : g < mach.functions.val.length), ∃ (x : RFx) (q kc : U32),
        (StructAcc .LinuxX86_64 mach.functions.val[g] x ∧
          BeamcCore.CertCheck.mach_verify.cert.cut_shape_why .LinuxX86_64 (alloc.vec.Vec.len low.functions) x =
            ok 0#u16) ∧
        mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = ok q ∧
        mach_verify.cert.grow_label x = ok kc ∧
        ∀ k, dep g k = depthB (absFx x Arch.x86) q.val kc.val k) ∧
      (∀ g k, mach.functions.val.length ≤ g → dep g k = false) := by
  have each : ∀ g, ∃ d : Nat → Bool,
      (∀ (hg : g < mach.functions.val.length), ∃ (x : RFx) (q kc : U32),
        (StructAcc .LinuxX86_64 mach.functions.val[g] x ∧
          BeamcCore.CertCheck.mach_verify.cert.cut_shape_why .LinuxX86_64 (alloc.vec.Vec.len low.functions) x =
            ok 0#u16) ∧
        mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = ok q ∧
        mach_verify.cert.grow_label x = ok kc ∧
        ∀ k, d k = depthB (absFx x Arch.x86) q.val kc.val k) ∧
      (mach.functions.val.length ≤ g → ∀ k, d k = false) := by
    intro g
    rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
    · obtain ⟨x, a, aw⟩ := h.shape hg
      obtain ⟨q, kc, hq, hkc, -⟩ := frame_depth_ok_ok' (arch := Arch.x86) a.depth
      exact ⟨fun k => depthB (absFx x Arch.x86) q.val kc.val k,
        fun _ => ⟨x, q, kc, ⟨a, aw⟩, hq, hkc, fun _ => rfl⟩, fun c => absurd c (by omega)⟩
    · exact ⟨fun _ => false, fun c => absurd c (by omega), fun _ _ => rfl⟩
  choose dep hdep hout using each
  -- function `g`'s ops with what 61 gives of them
  have pick : ∀ g ops, P.funcs[g]? = some ops → ∃ (fx : Fx) (q kc : Nat),
      fx.ops = ops ∧ LabelsOf fx.ops fx.labels ∧ fx.ops.length + 3 ≤ NONE ∧
      fx.labels.length ≤ NONE ∧ frameDepthB fx q kc = true ∧ ∀ k, dep g k = depthB fx q kc k := by
    intro g ops hf
    have hg := hin.funcs g ops hf
    have e := (hin.mfIn g hg).hops
    rw [hf] at e
    obtain ⟨x, q, kc, ⟨a, -⟩, hq, hkc, hd⟩ := hdep g hg
    have hops : (absFx x Arch.x86).ops = ops := by
      rw [absFx_ops, a.hmf, Option.some.inj e]
    obtain ⟨q', kc', hq', hkc', hfd⟩ := frame_depth_ok_ok' (arch := Arch.x86) a.depth
    rw [hq] at hq'; cases Result.ok_injective hq'
    rw [hkc] at hkc'; cases Result.ok_injective hkc'
    refine ⟨absFx x Arch.x86, q.val, kc.val, hops, ?_, ?_, ?_, hfd, hd⟩
    · rw [absFx_labels, absFx_ops, a.hmf]; exact a.labels
    · rw [absFx_ops, a.hmf]; exact a.small
    · rw [absFx_labels, List.length_map, a.nlabels]
      have := (mach.functions.val[g]).num_labels.hBounds
      simp [NONE]
      scalar_tac
  have at_op : ∀ g k op, P.opAt g k = some op → ∃ (fx : Fx) (q kc : Nat),
      fx.ops[k]? = some op ∧ frameDepthB fx q kc = true ∧ ∀ k, dep g k = depthB fx q kc k := by
    intro g k op hop
    obtain ⟨ops, hf, hk⟩ := opAt_ops hop
    obtain ⟨fx, q, kc, he, -, -, -, hfd, hd⟩ := pick g ops hf
    exact ⟨fx, q, kc, he ▸ hk, hfd, hd⟩
  refine ⟨dep, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdep, fun g k hg => hout g hg k⟩
  · intro g
    rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
    · obtain ⟨x, q, kc, -, -, -, hd⟩ := hdep g hg
      rw [hd]; exact depth_zero
    · exact hout g hg 0
  · intro g k fr hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    obtain ⟨-, h1, h2⟩ := frameDepth_enter hfd hk
    rw [hd, hd]; exact ⟨h1, h2⟩
  · intro g k fr hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    obtain ⟨-, h1, h2⟩ := frameDepth_exit hfd hk
    rw [hd, hd]; exact ⟨h1, h2⟩
  · intro g k op hop hkeep
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    rw [hd, hd]; exact frameDepth_next hfd hk hkeep
  · intro g k l j ops hf hk hl
    obtain ⟨fx, q, kc, he, hlab, hs, hn, hfd, hd⟩ := pick g ops hf
    rw [← he] at hk hl
    rw [hd, hd]; exact frameDepth_jmp hfd hlab hs hn hk hl
  · intro g k cc l j ops hf hk hl
    obtain ⟨fx, q, kc, he, hlab, hs, hn, hfd, hd⟩ := pick g ops hf
    rw [← he] at hk hl
    rw [hd, hd]; exact frameDepth_jcc hfd hlab hs hn hk hl
  · intro g k hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    rw [hd]; exact frameDepth_ret hfd hk
  · intro g k g' hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    rw [hd]; exact frameDepth_tailFunc hfd hk
  · intro g k r hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    rw [hd]; exact frameDepth_tailInd hfd hk
  · intro g k g' n hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    rw [hd]; exact frameDepth_callFunc hfd hk
  · intro g k r n hop
    obtain ⟨fx, q, kc, hk, hfd, hd⟩ := at_op g k _ hop
    rw [hd]; exact frameDepth_callInd hfd hk

/-- The table is down in a function without a frame. -/
theorem up_of_depth (hin : ProgIn mach P) {dep : Nat → Nat → Bool}
    (hdep : ∀ g (hg : g < mach.functions.val.length), ∃ (x : RFx) (q kc : U32),
      (StructAcc .LinuxX86_64 mach.functions.val[g] x ∧
        BeamcCore.CertCheck.mach_verify.cert.cut_shape_why .LinuxX86_64 (alloc.vec.Vec.len low.functions) x =
          ok 0#u16) ∧
      mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = ok q ∧
      mach_verify.cert.grow_label x = ok kc ∧
      ∀ k, dep g k = depthB (absFx x Arch.x86) q.val kc.val k)
    (hout : ∀ g k, mach.functions.val.length ≤ g → dep g k = false) :
    ∀ g k, dep g k = true → P.frameSize g ≠ 0 := by
  intro g k hk
  rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
  · obtain ⟨x, q, kc, ⟨a, -⟩, -, -, hd⟩ := hdep g hg
    rw [hd] at hk
    have hnz := frame_of_depth hk
    have e : (absFx x Arch.x86).frame = x.frame.val := rfl
    rw [(hin.mfIn g hg).frame, ← a.frame, ← e]
    exact hnz
  · rw [hout g k hg] at hk; cases hk

end

end BeamcProofs.CertCheck.StructProg
