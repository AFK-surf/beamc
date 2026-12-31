import BeamcProofs.CertCheck.CutArgLoc
import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.CertCheck.SegprodGrows

/-!
# The producer's x-register words (SRC-RET at the resolver; LV)

`xreg_word i` is the node of the 8-byte read at `ctx + CTX_OFF_X_REGS + 8 i`; `xreg_words n` are the first `n` of them,
the arguments of the barrier the packed-MFA resolver's call pushes. Each is written with the word the machine's memory
has there (`MachEv.ctxWord … (.xReg i)`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodSound

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.AddReach
open BeamcProofs.CertCheck.LiveWalk (grows_trans ovf_of_grows)
open BeamcProofs.RouteB.Checker.MachStepEffect (Writes)
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs ctx_off_val)

theorem u64_bv_ofNat (x : U64) : U64.bv x = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm

/-- **`xreg_word i`**: written with the 8 bytes at `ctx + 104 + 8 i`. -/
theorem xreg_word_writes {ar ar' : XA} {i : Usize} {w : U32} (hi16 : i.val < 16)
    (h : mach_verify.segprod.xreg_word ar i = ok (w, ar')) :
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar'.nodes.val <+: T.nodes.val →
      ar'.overflow = false → ∀ m : BeamcProofs.Sim.MState,
        Writes (wArena T) E (Reads.ofState m) w
          (m.mem.readSized (E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * i.val)) 8) := by
  unfold mach_verify.segprod.xreg_word at h
  obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at hk ha h
  generalize hkv : UScalar.cast .U64 (IScalar.hcast .U32 i3) = kv at hk
  have kval : kv.val = ctxOffXRegs + 8 * i.val := by
    have h32 := ctx_off_val i (by omega) hi2 hi3
    rw [← hkv, UScalar.cast_val_eq, h32]
    refine Nat.mod_eq_of_lt ?_
    show ctxOffXRegs + 8 * i.val < 2 ^ 64
    unfold ctxOffXRegs
    omega
  have gk := BeamcProofs.CertCheck.AddSound.imm_grows hk
  have ga := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) ha)
  have ga' : BeamcProofs.CertCheck.AddSound.Grows ar2 ar3 := ⟨ga.1, ga.2.1⟩
  have gm := BeamcProofs.CertCheck.AddSound.intern_grows h
  intro E ρ T cs pre no m
  have cs0 := cs
  obtain ⟨wf, sm, pv⟩ := cs
  have p3 : ar3.nodes.val <+: T.nodes.val := gm.1.trans pre
  have no3 := ovf_of_grows gm no
  have p2 : ar2.nodes.val <+: T.nodes.val := ga'.1.trans p3
  have no2 := ovf_of_grows ga' no3
  -- the context leaf
  have cAt : ∀ T' : XA, ar1.nodes.val <+: T'.nodes.val → ar1.overflow = false →
      (wArena T')[c.val]? = some .Ctx := by
    intro T' pre' no'
    have hc' := (BeamcProofs.CertCheck.AddSound.intern_node hc pre' no').1
    simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hc' (by simp [decodeLeaf])
  have kAt : ∀ T' : XA, ar2.nodes.val <+: T'.nodes.val → ar2.overflow = false →
      T'.nodes.val[k.val]? = some (.Imm kv) := by
    intro T' pre' no'
    unfold ssa_sym.sym.Arena.imm at hk
    exact (BeamcProofs.CertCheck.AddSound.intern_node hk pre' no').1
  have cW : ∀ T' : XA, CS E ρ T' → ar1.nodes.val <+: T'.nodes.val → ar1.overflow = false →
      Writes (wArena T') E (Reads.ofState m) c E.ctx := by
    intro T' c' pre' no'
    have hw := cAt T' pre' no'
    have hlt : c.val < T'.nodes.val.length := by simpa [wArena] using (List.getElem?_eq_some_iff.mp hw).1
    exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.ctx (ne_none_of_lt hlt c'.2.1) hw
  have hr : ∀ t : U32, (Reaches (wArena ar2) c.val t.val ∨ Reaches (wArena ar2) k.val t.val) →
      Later (CS E ρ) (EW E ρ (Reads.ofState m)) ar2 t := by
    intro t ht T' c' pre' no'
    have no1 := ovf_of_grows gk no'
    rcases ht with ht | ht
    · have e' : t = c := UScalar.eq_of_val_eq (reaches_leaf (cAt ar2 gk.1 no1) (by simp [kidsW]) ht)
      subst e'
      exact writes_evalC c'.2.2 (cW T' c' (gk.1.trans pre') no1)
    · have e' : t = k := UScalar.eq_of_val_eq
        (reaches_leaf (w_imm (kAt ar2 (List.prefix_refl _) no')) (by simp [kidsW]) ht)
      subst e'
      have hkT := kAt T' pre' no'
      exact writes_evalC c'.2.2 (BeamcProofs.RouteB.Checker.MachStepEffect.Writes.imm (E := E)
        (R := Reads.ofState m) (ne_none_of_lt (List.getElem?_eq_some_iff.mp hkT).1 c'.2.1) (w_imm hkT))
  have Wa : EW E ρ (Reads.ofState m) T a := (add_reach (ew_closed E ρ _) hr ha).2 T cs0 p3 no3
  have hv := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := evalC (wArena T) E ρ (Reads.ofState m)) ha).2.2
    T (sumVal_evalC pv wf sm) p3 no3
  have Wc := cW T cs0 (gk.1.trans p2) (ovf_of_grows gk no2)
  have ec := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wc.den Wc.tree
  have hkT := w_imm (kAt T p2 no2)
  have ek : evalC (wArena T) E ρ (Reads.ofState m) k.val = U64.bv kv := by
    rw [evalC_node wf hkT (by simp [isValueNode])]
    simp only [evalNode]
    rw [pv.imm _ _ hkT, BeamcProofs.CertCheck.PathValBridge.ofNat_val]
  have ea : evalC (wArena T) E ρ (Reads.ofState m) a.val =
      E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * i.val) := by
    rw [hv, ← ec, ek, u64_bv_ofNat, kval]
    simp [BeamcProofs.CertCheck.AddSound.sgn]
  unfold EW at Wa
  rw [ea] at Wa
  have hnode := (BeamcProofs.CertCheck.AddSound.intern_node h pre no).1
  have hw := in_mem8_w hn hnode
  have hlt : w.val < T.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
  have lt : a.val < w.val := by
    have := wf _ _ hw
    simp at this
    exact this
  exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.inMem (w := ⟨BitVec.ofNat 8 8⟩)
    (R := Reads.ofState m) (ne_none_of_lt hlt sm) hw lt (.inr (.inr (.inr rfl))) Wa

/-- The writes `ws` are `ws0` and then `n` writes of the first x registers' words, at addresses over the context leaf `c`
of the arena `ar`. -/
def XregNew (ws0 ws : List opt_verify.seg.Write) (n : Nat) (c : U32) (ar : XA) : Prop :=
  ∃ new, ws = ws0 ++ new ∧ new.length = n ∧ ∀ j (hj : j < new.length), ∃ a : U32, new[j].loc = .Mem a 8#u8 ∧
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar.nodes.val <+: T.nodes.val → ar.overflow = false →
      ρ c.val = E.ctx → ρ a.val = E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)

theorem xreg_results_loop_writes {ar ar' : XA} {n c ph : U32} {ws0 ws : alloc.vec.Vec opt_verify.seg.Write}
    (n16 : n.val ≤ 16) (h : mach_verify.segprod.xreg_results_loop ar n ws0 c ph 0#usize = ok (ws, ar')) :
    XregNew ws0.val ws.val n.val c ar' := by
  have nv : (UScalar.cast .Usize n).val = n.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  unfold mach_verify.segprod.xreg_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.xreg_results_loop.body n c ph x.1 x.2.1 x.2.2)
    (fun x => x.2.2.val ≤ n.val ∧ XregNew ws0.val x.2.1.val x.2.2.val c x.1)
    (fun y => XregNew ws0.val y.1.val n.val c y.2) ?_ ?_ (ar, ws0, 0#usize) (ws, ar')
    ⟨by simp, [], by simp, by simp, fun j hj => absurd hj (by simp)⟩ h
  · rintro ⟨ar1, out, i⟩ x' ⟨li, new, eo, ln, I⟩ hb
    dsimp only at li eo ln I
    unfold mach_verify.segprod.xreg_results_loop.body at hb
    simp only [lift, bind_ok] at hb
    split at hb
    swap
    · cases Result.ok_injective hb
    rename_i hc
    have hlt : i.val < n.val := by
      have h : i.val < (UScalar.cast .Usize n).val := hc
      omega
    obtain ⟨i3, h3, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i4, h4, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨k, ar2⟩, hk, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨a, ar3⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨out1, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i7, h7, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hk ha ho
    have e := ControlFlow.cont.inj (Result.ok_injective hb)
    subst e
    generalize hkv : UScalar.cast .U64 (IScalar.hcast .U32 i4) = kv at hk
    have kval : kv.val = ctxOffXRegs + 8 * i.val := by
      have h32 := ctx_off_val i (by omega) h3 h4
      rw [← hkv, UScalar.cast_val_eq, h32]
      refine Nat.mod_eq_of_lt ?_
      show ctxOffXRegs + 8 * i.val < 2 ^ 64
      unfold ctxOffXRegs
      omega
    have ei := BeamcProofs.Ssa.add1_ok _ _ h7
    have gk := BeamcProofs.CertCheck.AddSound.imm_grows hk
    have ga0 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) ha
    have ga : BeamcProofs.CertCheck.AddSound.Grows ar2 ar3 := ⟨ga0.1, ga0.2.1⟩
    refine ⟨by show i7.val ≤ n.val; omega,
      new ++ [{ loc := opt_verify.seg.Loc.Mem a 8#u8, val := ph }], ?_, ?_, fun j hj => ?_⟩
    · show out1.val = _
      rw [BeamcProofs.Ssa.push_ok _ _ _ ho, eo, List.append_assoc]
    · show _ = i7.val
      rw [List.length_append, ln, ei]
      rfl
    · by_cases lt : j < new.length
      · obtain ⟨a', hl, hv⟩ := I j lt
        refine ⟨a', by rw [List.getElem_append_left lt]; exact hl, fun E ρ T cs pre no hcx => ?_⟩
        exact hv E ρ T cs ((gk.1.trans ga.1).trans pre) (ovf_of_grows gk (ovf_of_grows ga no)) hcx
      · obtain rfl : j = i.val := by
          rw [List.length_append, List.length_singleton] at hj
          omega
        refine ⟨a, ?_, fun E ρ T cs pre no hcx => ?_⟩
        · rw [List.getElem_append_right (by omega)]
          simp only [ln, Nat.sub_self, List.getElem_cons_zero]
        · obtain ⟨-, sm, pv⟩ := cs
          have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv sm
          have pre3 : ar3.nodes.val <+: T.nodes.val := pre
          have no2 := ovf_of_grows ga no
          have hkT : T.nodes.val[k.val]? = some (.Imm kv) := by
            unfold ssa_sym.sym.Arena.imm at hk
            exact (BeamcProofs.CertCheck.AddSound.intern_node hk (ga.1.trans pre3) no2).1
          have hs := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) ha).2.2 T sv pre3 no
          rw [hs, hcx, sv.imm _ _ hkT]
          have ekv : U64.bv kv = BitVec.ofNat 64 (ctxOffXRegs + 8 * i.val) := by
            rw [← kval]
            exact u64_bv_ofNat kv
          rw [ekv]
          simp [BeamcProofs.CertCheck.AddSound.sgn]
  · rintro ⟨ar1, out, i⟩ y ⟨li, new, eo, ln, I⟩ hb
    dsimp only at li eo ln I
    unfold mach_verify.segprod.xreg_results_loop.body at hb
    simp only [lift, bind_ok] at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rename_i hc
      have e := ControlFlow.done.inj (Result.ok_injective hb)
      subst e
      have hge : ¬ i.val < (UScalar.cast .Usize n).val := hc
      have en : i.val = n.val := by omega
      exact ⟨new, eo, ln.trans en, I⟩

/-- **`xreg_results n`** adds the writes of the first `n` x registers' words, each 8 bytes at its address. -/
theorem xreg_results_writes {ar ar' : XA} {n : U32} {ws0 ws : alloc.vec.Vec opt_verify.seg.Write} (n16 : n.val ≤ 16)
    (h : mach_verify.segprod.xreg_results ar ws0 n = ok (ws, ar')) :
    ∃ new, ws.val = ws0.val ++ new ∧ new.length = n.val ∧ ∀ j (hj : j < new.length), ∃ a : U32,
      new[j].loc = .Mem a 8#u8 ∧
      ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        ρ a.val = E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * j) := by
  unfold mach_verify.segprod.xreg_results at h
  obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨ph, ar2⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have g : BeamcProofs.CertCheck.AddSound.Grows ar1 ar' :=
    BeamcProofs.CertCheck.LiveWalk.grows_trans (BeamcProofs.CertCheck.AddSound.imm_grows hp)
      (BeamcProofs.CertCheck.SegprodTrace.xreg_results_loop_grows h)
  obtain ⟨new, eo, ln, I⟩ := xreg_results_loop_writes n16 h
  refine ⟨new, eo, ln, fun j hj => ?_⟩
  obtain ⟨a, hl, hv⟩ := I j hj
  refine ⟨a, hl, fun E ρ T cs pre no => hv E ρ T cs pre no ?_⟩
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node hc (g.1.trans pre) (ovf_of_grows g no)).1
  exact cs.2.2.ctx _ (BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf]))

/-- **`xreg_words n`**: argument node `j` is written with x register `j`'s word. -/
theorem xreg_words_writes {ar ar' : XA} {n : U32} {args : alloc.vec.Vec U32}
    (h : mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar')) :
    args.val.length = n.val ∧ n.val ≤ 16 ∧
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar'.nodes.val <+: T.nodes.val →
      ar'.overflow = false → ∀ (m : BeamcProofs.Sim.MState) j (hj : j < args.val.length),
        Writes (wArena T) E (Reads.ofState m) args.val[j]
          (m.mem.readSized (E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) 8) := by
  unfold mach_verify.segprod.xreg_words at h
  simp only [lift, bind_ok] at h
  have nv : (UScalar.cast .Usize n).val = n.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hle
  have n16 : n.val ≤ 16 := by
    have : ¬ (UScalar.cast .Usize n).val > abi.CTX_X_REG_COUNT.val := hle
    rw [nv] at this
    have c16 : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
    omega
  obtain ⟨⟨ar1, out⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold mach_verify.segprod.xreg_words_loop at hl
  have key := BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec U32 × Usize) => mach_verify.segprod.xreg_words_loop.body n x.1 x.2.1 x.2.2)
    (fun x => x.2.1.val.length = x.2.2.val ∧ x.2.2.val ≤ n.val ∧
      ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → x.1.nodes.val <+: T.nodes.val →
        x.1.overflow = false → ∀ (m : BeamcProofs.Sim.MState) j (hj : j < x.2.1.val.length),
          Writes (wArena T) E (Reads.ofState m) x.2.1.val[j]
            (m.mem.readSized (E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) 8))
    (fun y => y.2.val.length = n.val ∧
      ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → y.1.nodes.val <+: T.nodes.val →
        y.1.overflow = false → ∀ (m : BeamcProofs.Sim.MState) j (hj : j < y.2.val.length),
          Writes (wArena T) E (Reads.ofState m) y.2.val[j]
            (m.mem.readSized (E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) 8)) ?_ ?_ _ _
    ⟨rfl, Nat.zero_le _, fun _ _ _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩ hl
  · exact ⟨key.1, n16, key.2⟩
  · rintro ⟨a0, out0, i⟩ ⟨a1, out1, i1⟩ ⟨l1, l2, g⟩ step
    unfold mach_verify.segprod.xreg_words_loop.body at step
    dsimp only at step l1 l2 g ⊢
    simp only [lift, bind_ok] at step
    split at step
    · rename_i hlt
      have hlt' : i.val < n.val := by have : i.val < (UScalar.cast .Usize n).val := hlt; omega
      obtain ⟨⟨x, a2⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ho' := BeamcProofs.Ssa.push_ok _ _ _ ho
      have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
      refine ⟨by rw [ho']; simp; omega, by omega, fun E ρ T cs pre no m j hj => ?_⟩
      have gx := BeamcProofs.CertCheck.SegprodTrace.xreg_word_grows hx
      simp only [ho'] at hj ⊢
      by_cases hjl : j < out0.val.length
      · rw [List.getElem_append_left hjl]
        exact g E ρ T cs (gx.1.trans pre) (ovf_of_grows gx no) m j hjl
      · have hji : j = out0.val.length := by simp at hj; omega
        subst hji
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [l1]
        exact xreg_word_writes (by omega) hx E ρ T cs pre no m
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨a0, out0, i⟩ ⟨a1, out1⟩ ⟨l1, l2, g⟩ step
    unfold mach_verify.segprod.xreg_words_loop.body at step
    dsimp only at step l1 l2 g ⊢
    simp only [lift, bind_ok] at step
    split at step
    · obtain ⟨⟨x, a2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      exact absurd (Result.ok_injective step) (by simp)
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have : ¬ i.val < (UScalar.cast .Usize n).val := hge
      exact ⟨by omega, g⟩

end BeamcProofs.CertCheck.SegprodSound
