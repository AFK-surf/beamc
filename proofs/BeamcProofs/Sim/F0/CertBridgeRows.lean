/-
# The Bridge, step 3: the row checks

For each row check of `crates/beamc-core/src/mach_verify/cert.rs` (`silent_row`, `reds_row`,
`jump_row`, `return_row`, `raise_row`, `tail_mfa_row`, `tail_direct_row`): the extracted check
returning `ok (Ok ())` implies the mirror's check (`Sim/F0/CertCheck.lean`) is `true` on the
abstraction `absFx` of the extracted `Fx` (`Sim/F0/CertBridge.lean`).

The leaf functions are P2's (`CertBridge.lean`); this file adds the few leaves only the rows use
(`imm_for`, `const_typed`, the derived `PartialEq` of `VLoc`) and one induction lemma per loop.
-/
import BeamcProofs.Sim.F0.CertBridge
import BeamcProofs.Spec.ValueAbi
import BeamcProofs.Lift.AtomTable

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open Classical

noncomputable section

variable {x : RFx} {arch : Arch}


/-! ## Monad plumbing -/

theorem bind_ok_iff {α β} {m : Result α} {g : α → Result β} {y : β} :
    (Std.bind m g) = .ok y ↔ ∃ a, m = .ok a ∧ g a = .ok y := by
  cases m <;> simp

/-! ## Derived equalities -/

theorem vloc_eq_ok {a b : RVLoc} {r : Bool}
    (h : mach_verify.cert.VLoc.Insts.CoreCmpPartialEqVLoc.eq a b = .ok r) :
    r = decide (a = b) := by
  cases a <;> cases b <;>
    simp_all [mach_verify.cert.VLoc.Insts.CoreCmpPartialEqVLoc.eq,
      mach_verify.cert.VLoc.read_discriminant, core.cmp.impls.PartialEqU8.eq,
      core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqU64.eq, lift]

/-- `Option<VLoc> != Option<VLoc>` (the derived `PartialEq`). -/
theorem opt_vloc_ne_ok {o o' : Option RVLoc} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      (BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption
        mach_verify.cert.VLoc.Insts.CoreCmpPartialEqVLoc) o o' = .ok r) :
    r = !decide (o = o') := by
  simp only [core.cmp.PartialEq.ne.trait_default] at h
  unfold core.cmp.PartialEq.ne.default at h
  simp only [BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  cases o <;> cases o' <;> simp_all [read_discriminant]
  · rename_i a b
    obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
    have := vloc_eq_ok hq
    simp at h
    subst this
    cases r <;> simp_all

/-- `Option<ValType> == Option<ValType>` (the derived `PartialEq`). -/
theorem opt_valtype_eq_ok {o o' : Option ssa.ValType} {r : Bool}
    (h : BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      BeamcCore.MachVerify.ssa.ValType.Insts.CoreCmpPartialEqValType o o' = .ok r) :
    r = decide (o = o') := by
  simp only [BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  cases o <;> cases o' <;> simp_all [read_discriminant]
  · rename_i a b
    cases a <;> cases b <;>
      simp_all [BeamcCore.MachVerify.ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
        read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant]

/-! ## Leaves only the rows use -/

theorem const_typed_ok {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {b : Bool}
    (h : mach_verify.cert.const_typed f ins = .ok b) : b = constTyped f ins := by
  cases ins
  case ConstSmall d v =>
    simp only [mach_verify.cert.const_typed] at h
    obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
    have tt := ty_of_ok ht
    obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
    have qq := opt_valtype_eq_ok hq
    simp only [tyOf] at tt
    subst tt qq
    simp only [constTyped, SsaSym.TyIs]
    split at h
    · simp_all
    · have := opt_valtype_eq_ok h
      simp_all
      congr
  case ConstAtom d a =>
    simp only [mach_verify.cert.const_typed] at h
    obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
    have tt := ty_of_ok ht
    have qq := opt_valtype_eq_ok h
    simp only [tyOf] at tt
    subst tt qq
    simp [constTyped, SsaSym.TyIs]
    congr
  case ConstNil d =>
    simp only [mach_verify.cert.const_typed] at h
    obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
    have tt := ty_of_ok ht
    have qq := opt_valtype_eq_ok h
    simp only [tyOf] at tt
    subst tt qq
    simp [constTyped, SsaSym.TyIs]
    congr
  all_goals (simp [mach_verify.cert.const_typed] at h; simp [constTyped, ← h])

theorem u64_eq_iff_val {w t : U64} : w = t ↔ w.val = t.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem bv_ofNat_iff (w : U64) (k : Nat) : w.bv = BitVec.ofNat 64 k ↔ w.val = k % 2 ^ 64 := by
  constructor
  · intro h; show w.bv.toNat = _; rw [h, BitVec.toNat_ofNat]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact h

theorem bv_ofInt_iff (w : U64) (i : Int) :
    w.bv = BitVec.ofInt 64 i ↔ w.val = (i % 2 ^ 64).toNat := by
  constructor
  · intro h; show w.bv.toNat = _; rw [h]; simp [BitVec.toNat_ofInt]
  · intro h; apply BitVec.eq_of_toNat_eq
    have h' : w.bv.toNat = (i % 2 ^ 64).toNat := h
    rw [h']; simp [BitVec.toNat_ofInt]

theorem i64_hcast_val (n : I64) : (IScalar.hcast .U64 n : U64).val = (n.val % 2 ^ 64).toNat := by
  rw [IScalar.hcast_val_eq]; rfl

theorem imm_for_ok {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {w : U64} {b : Bool}
    (h : mach_verify.cert.imm_for f ins w = .ok b) : b = decide (ImmFor f ins w.bv) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have hT : ∀ d t, SsaSym.TyIs f d t ↔ tyOf f d = some t := fun _ _ => Iff.rfl
  cases ins with
  | ConstSmall d n =>
    simp only [mach_verify.cert.imm_for] at h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    change beamc_core.abi.encode_small n = _ at ho
    obtain ⟨at', hat, h⟩ := bind_ok_iff.mp h
    have hat' : at' = true ↔ (tyOf f d = some .Term ∧ IsFixnum n.val ∧
        w.bv = BitVec.ofNat 64 (encodeSmall n.val).toNat) := by
      by_cases hfx : IsFixnum n.val
      · obtain ⟨t, ht, htv⟩ := BeamcProofs.Spec.encodeSmall_eq_abi n hfx
        rw [ht] at ho
        have hot : o = some t := by simpa using ho.symm
        subst hot
        simp only at hat
        obtain ⟨o1, ho1, hat⟩ := bind_ok_iff.mp hat
        have e1 := ty_of_ok ho1
        subst e1
        obtain ⟨q, hq, hat⟩ := bind_ok_iff.mp hat
        have e2 := opt_valtype_eq_ok hq
        subst e2
        rw [bv_ofNat_iff, Nat.mod_eq_of_lt (UInt64.toNat_lt _), htv]
        by_cases e : tyOf f d = some .Term
        · simp only [e, decide_true, if_true, Result.ok.injEq] at hat
          subst hat
          simp [hfx, e, u64_eq_iff_val]
        · simp only [e, decide_false, Bool.false_eq_true, if_false, Result.ok.injEq] at hat
          subst hat
          simp [e]
      · have hs := BeamcProofs.Abi.encode_small_spec n
        rw [if_neg (by simpa [IsFixnum, fixMin, fixMax, BeamcProofs.Abi.smallMin,
          BeamcProofs.Abi.smallMax] using hfx)] at hs
        rw [hs] at ho
        have hon : o = none := by simpa using ho.symm
        subst hon
        simp only [Result.ok.injEq] at hat
        subst hat
        simp [hfx]
    simp only [ImmFor, hT]
    by_cases ha : at' = true
    · rw [if_pos ha] at h
      have hb : b = true := by simpa using h.symm
      subst hb
      simp only [true_iff]
      exact Or.inl (hat'.mp ha)
    · rw [if_neg ha] at h
      have hnt := fun c => ha (hat'.mpr c)
      obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
      have e1 := ty_of_ok ho1
      subst e1
      obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
      have e2 := opt_valtype_eq_ok hq
      subst e2
      by_cases e : tyOf f d = some .I64
      · simp only [e, decide_true, if_true, lift, bind_ok, Result.ok.injEq] at h
        subst h
        rw [bv_ofInt_iff]
        simp [e, u64_eq_iff_val, i64_hcast_val]
      · simp only [e, decide_false, Bool.false_eq_true, if_false, Result.ok.injEq] at h
        subst h
        simp only [Bool.false_eq_true, false_iff, not_or]
        exact ⟨hnt, fun c => e c.1⟩
  | ConstAtom d a =>
    simp only [mach_verify.cert.imm_for] at h
    obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
    change beamc_core.abi.encode_atom a = _ at hi
    obtain ⟨t, ht, htv⟩ := BeamcProofs.Spec.encodeAtom_eq_abi a
    rw [ht] at hi
    have hti : t = i := by simpa using hi
    subst hti
    simp only [Result.ok.injEq] at h
    subst h
    have ha : a.val < 2 ^ 32 := by scalar_tac
    simp only [ImmFor, bv_ofNat_iff, htv, decide_eq_true_iff, u64_eq_iff_val, ha, true_and]
    rw [Nat.mod_eq_of_lt (show t.val < 2 ^ 64 by scalar_tac)]
  | ConstNil d =>
    simp only [mach_verify.cert.imm_for, Result.ok.injEq] at h
    subst h
    have e : BeamcCore.MachVerify.abi.TERM_NIL = 27#u64 := by
      unfold BeamcCore.MachVerify.abi.TERM_NIL; rfl
    have e2 : termNil.toNat = 27 := rfl
    simp only [ImmFor, e, e2, bv_ofNat_iff, decide_eq_true_iff, u64_eq_iff_val]
    simp
  | _ =>
    simp only [mach_verify.cert.imm_for, Result.ok.injEq] at h
    subst h
    simp [ImmFor]

/-! ## `silent_row` -/

theorem vec_index_ok {α} {v : alloc.vec.Vec α} {i : Usize} {e : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok e) :
    ∃ hi : i.val < v.val.length, e = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e' : v[i.val]? = v.val[i.val]? := rfl
  rw [e'] at h
  by_cases hi : i.val < v.val.length
  · rw [List.getElem?_eq_getElem hi] at h
    simp at h
    exact ⟨hi, h.symm⟩
  · rw [List.getElem?_eq_none (by omega)] at h
    simp at h

theorem getElem?_some' {α} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    ∃ hi : i < l.length, l[i] = a := by
  rw [List.getElem?_eq_some_iff] at h; exact h

theorem slice_index_ok' {α} {s : Slice α} {i : Usize} {x : α} (h : Slice.index_usize s i = .ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    simp at h
    obtain ⟨hi, he⟩ := getElem?_some' hx
    exact ⟨hi, h ▸ he.symm⟩

theorem add_one_ok {i j : Usize} (h : i + 1#usize = Result.ok j) : j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i 1#usize
  rw [h] at arithmetic
  simpa using arithmetic.2.1

/-- The shape of every accumulating loop of `cert.rs` (`while j < len { if !check(j) { ok = false };
j += 1 }`): from one unfolding step, the loop returning `true` means every index from `j` on
passed. -/
theorem loop_all_of (len : Nat) (P : Nat → Prop) (f : Usize → Bool → Result Bool)
    (hstop : ∀ j ok1 r, len ≤ j.val → f j ok1 = .ok r → r = ok1)
    (hstep : ∀ j ok1, j.val < len → f j ok1 = .ok true →
      ∃ j1 ok2, j1.val = j.val + 1 ∧ f j1 ok2 = .ok true ∧ (ok2 = true → ok1 = true ∧ P j.val)) :
    ∀ j ok1, f j ok1 = .ok true → ok1 = true ∧ ∀ k, j.val ≤ k → k < len → P k := by
  suffices H : ∀ n j ok1, len - j.val = n → f j ok1 = .ok true →
      ok1 = true ∧ ∀ k, j.val ≤ k → k < len → P k from
    fun j ok1 h => H _ j ok1 rfl h
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    have := hstop j ok1 true (by omega) h
    exact ⟨this.symm, fun k hk hk' => by omega⟩
  | succ n ih =>
    intro j ok1 hn h
    obtain ⟨j1, ok2, hj1, h1, hcur⟩ := hstep j ok1 (by omega) h
    obtain ⟨hok2, hrest⟩ := ih j1 ok2 (by omega) h1
    obtain ⟨hok1, hp⟩ := hcur hok2
    refine ⟨hok1, fun k hk hk' => ?_⟩
    rcases Nat.lt_or_ge j.val k with hlt | hle
    · exact hrest k (by omega) hk'
    · have : k = j.val := by omega
      subst this; exact hp

/-- One entry of `silent_row`'s loop: the extracted body's verdict on entry `e1`. -/
theorem silent_entry_ok (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr} {e1 : RLoc}
    {isd ok1 ok2 : Bool} {fx1 : RFx}
    (hisd : isd = match constDst ins with
      | none => false
      | some d => decide (d = e1.id))
    (hp : (if isd = true then
        match e1.loc with
        | mach_verify.cert.VLoc.Reg _ => Result.ok (x, false)
        | mach_verify.cert.VLoc.Slot _ => Result.ok (x, false)
        | mach_verify.cert.VLoc.Imm w => do
          let b ← mach_verify.cert.imm_for x.f ins w
          let b1 ← if b = true then Result.ok ok1 else Result.ok false
          Result.ok (x, b1)
      else do
        let o ← mach_verify.cert.Fx.loc x i e1.id
        let b ← core.cmp.PartialEq.ne.trait_default
          (BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption
            mach_verify.cert.VLoc.Insts.CoreCmpPartialEqVLoc) o (some e1.loc)
        let b1 ← if b = true then Result.ok false else Result.ok ok1
        Result.ok (x, b1)) = Result.ok (fx1, ok2)) :
    fx1 = x ∧ (ok2 = true →
      ok1 = true ∧ silentLocOk (absFx x arch) i.val ins (locAbs e1) = true) := by
  split at hp
  · rename_i hT
    cases hl : e1.loc with
    | Reg r => simp [hl] at hp; exact ⟨hp.1.symm, fun h => by simp_all⟩
    | Slot o => simp [hl] at hp; exact ⟨hp.1.symm, fun h => by simp_all⟩
    | Imm w =>
      simp only [hl] at hp
      obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
      obtain ⟨b1, hb1, hp⟩ := bind_ok_iff.mp hp
      simp only [Result.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hb' := imm_for_ok hb
      refine ⟨rfl, fun hok => ?_⟩
      have hbt : b = true ∧ ok1 = true := by
        cases b
        · simp at hb1; subst hb1; simp at hok
        · simp at hb1; subst hb1; exact ⟨rfl, hok⟩
      obtain ⟨hbt, hok1⟩ := hbt
      refine ⟨hok1, ?_⟩
      cases hd : constDst ins with
      | none => simp [hd] at hisd; rw [hisd] at hT; simp at hT
      | some d =>
        simp [hd] at hisd
        simp only [silentLocOk, hd, locAbs, hl, vlocAbs, absFx]
        have : d.val = e1.id.val := by
          rw [← UScalar.eq_equiv]; simpa [hT] using hisd.symm
        simp only [this, if_true]
        have h' := hb' ▸ hbt
        simp only [decide_eq_true_eq] at h'
        exact decide_eq_true h'
  · rename_i hF
    obtain ⟨o, ho, hp⟩ := bind_ok_iff.mp hp
    obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
    obtain ⟨b1, hb1, hp⟩ := bind_ok_iff.mp hp
    simp only [Result.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hb' := opt_vloc_ne_ok hb
    have hl := loc_ok' (arch := arch) asc ho
    refine ⟨rfl, fun hok => ?_⟩
    have hbf : b = false ∧ ok1 = true := by
      cases b
      · simp at hb1; subst hb1; exact ⟨rfl, hok⟩
      · simp at hb1; subst hb1; simp at hok
    obtain ⟨hbf, hok1⟩ := hbf
    refine ⟨hok1, ?_⟩
    have hoe : o = some e1.loc := by
      simp [hbf] at hb'; exact hb'
    subst hoe
    simp at hl
    cases hd : constDst ins with
    | none =>
      simp only [silentLocOk, hd, locAbs]
      simp [← hl]
    | some d =>
      simp [hd] at hisd
      have : ¬ d.val = e1.id.val := by
        intro hc; apply hF; rw [hisd]; simp [UScalar.eq_equiv, hc]
      simp only [silentLocOk, hd, locAbs]
      simp [← hl, this]

/-- `silent_row`'s loop (the extraction has four copies, `silent_row_loop0` … `loop3`, one per
branch; they differ only in how `fx` is passed). -/
theorem silent_row_loop0_ok (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr}
    {r2 : RRow} :
    ∀ (n : Nat) (j : Usize) (ok1 : Bool), r2.loc.val.length - j.val = n →
      mach_verify.cert.silent_row_loop0 x i ins (constDst ins) r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ k (hk : k < r2.loc.val.length), j.val ≤ k →
        silentLocOk (absFx x arch) i.val ins (locAbs r2.loc.val[k]) = true := by
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop0 at h
    have hge : ¬ (j.val < r2.loc.val.length) := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_neg (by scalar_tac)] at h
    simp at h
    exact ⟨h, fun k hk hjk => by omega⟩
  | succ n ih =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop0 at h
    have hlt : j.val < r2.loc.val.length := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨e, he, h2⟩ := bind_ok_iff.mp h
    obtain ⟨_, he'⟩ := vec_index_ok he
    obtain ⟨⟨e1, isd⟩, hq, h3⟩ := bind_ok_iff.mp h2
    have hq' : e1 = e ∧ isd = match constDst ins with
        | none => false
        | some d => decide (d = e1.id) := by
      cases hd : constDst ins <;> simp only [hd, Result.ok.injEq, Prod.mk.injEq] at hq <;>
        obtain ⟨rfl, rfl⟩ := hq <;> simp
    obtain ⟨rfl, hisd⟩ := hq'
    obtain ⟨⟨fx1, ok2⟩, hp, h4⟩ := bind_ok_iff.mp h3
    obtain ⟨j1, hj1, h5⟩ := bind_ok_iff.mp h4
    have hj1v := add_one_ok hj1
    obtain ⟨rfl, hent⟩ := silent_entry_ok (arch := arch) asc hisd hp
    obtain ⟨hok2, hrest⟩ := ih j1 ok2 (by omega) h5
    obtain ⟨hok1, hcur⟩ := hent hok2
    refine ⟨hok1, fun k hk hjk => ?_⟩
    rcases Nat.lt_or_ge j.val k with hlt' | hle
    · exact hrest k hk (by omega)
    · have : k = j.val := by omega
      subst this
      rw [← he']; exact hcur

/-- The same for the copies of the loop that pass `fx` field by field (`loop1`, `loop3`). -/
theorem silent_entry_ok' (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr} {e1 : RLoc}
    {isd ok1 ok2 : Bool}
    (hisd : isd = match constDst ins with
      | none => false
      | some d => decide (d = e1.id))
    (hp : (if isd = true then
        match e1.loc with
        | mach_verify.cert.VLoc.Reg _ => Result.ok false
        | mach_verify.cert.VLoc.Slot _ => Result.ok false
        | mach_verify.cert.VLoc.Imm w => do
          let b ← mach_verify.cert.imm_for x.f ins w
          if b = true then Result.ok ok1 else Result.ok false
      else do
        let o ← mach_verify.cert.Fx.loc x i e1.id
        let b ← core.cmp.PartialEq.ne.trait_default
          (BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption
            mach_verify.cert.VLoc.Insts.CoreCmpPartialEqVLoc) o (some e1.loc)
        if b = true then Result.ok false else Result.ok ok1) = Result.ok ok2) :
    ok2 = true →
      ok1 = true ∧ silentLocOk (absFx x arch) i.val ins (locAbs e1) = true := by
  intro hok
  split at hp
  · rename_i hT
    cases hl : e1.loc with
    | Reg r => simp [hl] at hp; subst hp; simp at hok
    | Slot o => simp [hl] at hp; subst hp; simp at hok
    | Imm w =>
      simp only [hl] at hp
      obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
      have hb1 := hp
      have hb' := imm_for_ok hb
      have hbt : b = true ∧ ok1 = true := by
        cases b
        · simp at hb1; subst hb1; simp at hok
        · simp at hb1; subst hb1; exact ⟨rfl, hok⟩
      obtain ⟨hbt, hok1⟩ := hbt
      refine ⟨hok1, ?_⟩
      cases hd : constDst ins with
      | none => simp [hd] at hisd; rw [hisd] at hT; simp at hT
      | some d =>
        simp [hd] at hisd
        simp only [silentLocOk, hd, locAbs, hl, vlocAbs, absFx]
        have : d.val = e1.id.val := by
          rw [← UScalar.eq_equiv]; simpa [hT] using hisd.symm
        simp only [this, if_true]
        have h' := hb' ▸ hbt
        simp only [decide_eq_true_eq] at h'
        exact decide_eq_true h'
  · rename_i hF
    obtain ⟨o, ho, hp⟩ := bind_ok_iff.mp hp
    obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
    have hb1 := hp
    have hb' := opt_vloc_ne_ok hb
    have hl := loc_ok' (arch := arch) asc ho
    have hbf : b = false ∧ ok1 = true := by
      cases b
      · simp at hb1; subst hb1; exact ⟨rfl, hok⟩
      · simp at hb1; subst hb1; simp at hok
    obtain ⟨hbf, hok1⟩ := hbf
    refine ⟨hok1, ?_⟩
    have hoe : o = some e1.loc := by
      simp [hbf] at hb'; exact hb'
    subst hoe
    simp at hl
    cases hd : constDst ins with
    | none =>
      simp only [silentLocOk, hd, locAbs]
      simp [← hl]
    | some d =>
      simp [hd] at hisd
      have : ¬ d.val = e1.id.val := by
        intro hc; apply hF; rw [hisd]; simp [UScalar.eq_equiv, hc]
      simp only [silentLocOk, hd, locAbs]
      simp [← hl, this]

/-- `silent_row_loop1` (and `loop1`): `fx` passed field by field. -/
theorem silent_row_loop1_ok (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr}
    {r2 : RRow} :
    ∀ (n : Nat) (j : Usize) (ok1 : Bool), r2.loc.val.length - j.val = n →
      mach_verify.cert.silent_row_loop1 x.a x.f x.mf x.frame x.save x.label_at x.block_row x.cert i ins (constDst ins) r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ k (hk : k < r2.loc.val.length), j.val ≤ k →
        silentLocOk (absFx x arch) i.val ins (locAbs r2.loc.val[k]) = true := by
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop1 at h
    have hge : ¬ (j.val < r2.loc.val.length) := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_neg (by scalar_tac)] at h
    simp at h
    exact ⟨h, fun k hk hjk => by omega⟩
  | succ n ih =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop1 at h
    have hlt : j.val < r2.loc.val.length := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨e, he, h2⟩ := bind_ok_iff.mp h
    obtain ⟨_, he'⟩ := vec_index_ok he
    obtain ⟨⟨e1, isd⟩, hq, h3⟩ := bind_ok_iff.mp h2
    have hq' : e1 = e ∧ isd = match constDst ins with
        | none => false
        | some d => decide (d = e1.id) := by
      cases hd : constDst ins <;> simp only [hd, Result.ok.injEq, Prod.mk.injEq] at hq <;>
        obtain ⟨rfl, rfl⟩ := hq <;> simp
    obtain ⟨rfl, hisd⟩ := hq'
    obtain ⟨ok2, hp, h4⟩ := bind_ok_iff.mp h3
    obtain ⟨j1, hj1, h5⟩ := bind_ok_iff.mp h4
    have hj1v := add_one_ok hj1
    have hent := silent_entry_ok' (arch := arch) asc hisd hp
    obtain ⟨hok2, hrest⟩ := ih j1 ok2 (by omega) h5
    obtain ⟨hok1, hcur⟩ := hent hok2
    refine ⟨hok1, fun k hk hjk => ?_⟩
    rcases Nat.lt_or_ge j.val k with hlt' | hle
    · exact hrest k hk (by omega)
    · have : k = j.val := by omega
      subst this
      rw [← he']; exact hcur

/-- `silent_row`'s loop (the extraction has four copies, `silent_row_loop2` … `loop3`, one per
branch; they differ only in how `fx` is passed). -/
theorem silent_row_loop2_ok (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr}
    {r2 : RRow} :
    ∀ (n : Nat) (j : Usize) (ok1 : Bool), r2.loc.val.length - j.val = n →
      mach_verify.cert.silent_row_loop2 x i ins (constDst ins) r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ k (hk : k < r2.loc.val.length), j.val ≤ k →
        silentLocOk (absFx x arch) i.val ins (locAbs r2.loc.val[k]) = true := by
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop2 at h
    have hge : ¬ (j.val < r2.loc.val.length) := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_neg (by scalar_tac)] at h
    simp at h
    exact ⟨h, fun k hk hjk => by omega⟩
  | succ n ih =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop2 at h
    have hlt : j.val < r2.loc.val.length := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨e, he, h2⟩ := bind_ok_iff.mp h
    obtain ⟨_, he'⟩ := vec_index_ok he
    obtain ⟨⟨e1, isd⟩, hq, h3⟩ := bind_ok_iff.mp h2
    have hq' : e1 = e ∧ isd = match constDst ins with
        | none => false
        | some d => decide (d = e1.id) := by
      cases hd : constDst ins <;> simp only [hd, Result.ok.injEq, Prod.mk.injEq] at hq <;>
        obtain ⟨rfl, rfl⟩ := hq <;> simp
    obtain ⟨rfl, hisd⟩ := hq'
    obtain ⟨⟨fx1, ok2⟩, hp, h4⟩ := bind_ok_iff.mp h3
    obtain ⟨j1, hj1, h5⟩ := bind_ok_iff.mp h4
    have hj1v := add_one_ok hj1
    obtain ⟨rfl, hent⟩ := silent_entry_ok (arch := arch) asc hisd hp
    obtain ⟨hok2, hrest⟩ := ih j1 ok2 (by omega) h5
    obtain ⟨hok1, hcur⟩ := hent hok2
    refine ⟨hok1, fun k hk hjk => ?_⟩
    rcases Nat.lt_or_ge j.val k with hlt' | hle
    · exact hrest k hk (by omega)
    · have : k = j.val := by omega
      subst this
      rw [← he']; exact hcur

/-- `silent_row_loop3` (and `loop1`): `fx` passed field by field. -/
theorem silent_row_loop3_ok (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr}
    {r2 : RRow} :
    ∀ (n : Nat) (j : Usize) (ok1 : Bool), r2.loc.val.length - j.val = n →
      mach_verify.cert.silent_row_loop3 x.a x.f x.mf x.frame x.save x.label_at x.block_row x.cert i ins (constDst ins) r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ k (hk : k < r2.loc.val.length), j.val ≤ k →
        silentLocOk (absFx x arch) i.val ins (locAbs r2.loc.val[k]) = true := by
  intro n
  induction n with
  | zero =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop3 at h
    have hge : ¬ (j.val < r2.loc.val.length) := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_neg (by scalar_tac)] at h
    simp at h
    exact ⟨h, fun k hk hjk => by omega⟩
  | succ n ih =>
    intro j ok1 hn h
    unfold mach_verify.cert.silent_row_loop3 at h
    have hlt : j.val < r2.loc.val.length := by omega
    simp only [alloc.vec.Vec.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨e, he, h2⟩ := bind_ok_iff.mp h
    obtain ⟨_, he'⟩ := vec_index_ok he
    obtain ⟨⟨e1, isd⟩, hq, h3⟩ := bind_ok_iff.mp h2
    have hq' : e1 = e ∧ isd = match constDst ins with
        | none => false
        | some d => decide (d = e1.id) := by
      cases hd : constDst ins <;> simp only [hd, Result.ok.injEq, Prod.mk.injEq] at hq <;>
        obtain ⟨rfl, rfl⟩ := hq <;> simp
    obtain ⟨rfl, hisd⟩ := hq'
    obtain ⟨ok2, hp, h4⟩ := bind_ok_iff.mp h3
    obtain ⟨j1, hj1, h5⟩ := bind_ok_iff.mp h4
    have hj1v := add_one_ok hj1
    have hent := silent_entry_ok' (arch := arch) asc hisd hp
    obtain ⟨hok2, hrest⟩ := ih j1 ok2 (by omega) h5
    obtain ⟨hok1, hcur⟩ := hent hok2
    refine ⟨hok1, fun k hk hjk => ?_⟩
    rcases Nat.lt_or_ge j.val k with hlt' | hle
    · exact hrest k hk (by omega)
    · have : k = j.val := by omega
      subst this
      rw [← he']; exact hcur

/-- The common tail of `silent_row` once the location loop accepted row `r` at `i + 1`. -/
theorem silent_tail_ok {i i1 : Usize} {ins : ssa.SsaInstr} {i2 i3 i4 i5 : U32} {r : RRow}
    (hi1 : i + 1#usize = Result.ok i1)
    (hi2 : mach_verify.cert.Fx.op_at x i1 = Result.ok i2)
    (hi3 : mach_verify.cert.Fx.op_at x i = Result.ok i3)
    (h23 : ¬ (i2 != i3) = true)
    (hi4 : mach_verify.cert.Fx.rank x i1 = Result.ok i4)
    (hi5 : mach_verify.cert.Fx.rank x i = Result.ok i5)
    (h45 : ¬ i4 >= i5)
    (hr : mach_verify.cert.Fx.row x i1 = Result.ok (some r))
    (hlocs : ∀ k (hk : k < r.loc.val.length),
      silentLocOk (absFx x arch) i.val ins (locAbs r.loc.val[k]) = true) :
    decide ((absFx x arch).opAtR (i.val + 1) = (absFx x arch).opAtR i.val) = true ∧
    decide ((absFx x arch).rank (i.val + 1) < (absFx x arch).rank i.val) = true ∧
    (match (absFx x arch).row (i.val + 1) with
      | some r2 => r2.loc.all (silentLocOk (absFx x arch) i.val ins)
      | none => false) = true := by
  have e1 := add_one_ok hi1
  have o2 := op_at_ok (arch := arch) hi2
  have o3 := op_at_ok (arch := arch) hi3
  have r4 := rank_ok (arch := arch) hi4
  have r5 := rank_ok (arch := arch) hi5
  have rw' := row_ok (arch := arch) hr
  rw [e1] at o2 r4 rw'
  have h23' : i2 = i3 := by
    apply (UScalar.eq_equiv _ _).mpr; simpa using h23
  have h45' : i4.val < i5.val := by simp at h45; scalar_tac
  refine ⟨?_, ?_, ?_⟩
  · simp only [decide_eq_true_eq]; rw [← o2, ← o3, h23']
  · simp only [decide_eq_true_eq]; rw [← r4, ← r5]; exact h45'
  · rw [← rw']
    simp only [Option.map_some, rowAbs, List.all_map, List.all_eq_true]
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact hlocs k hk

theorem silent_row_ok (asc : RowsAscending x) {i : Usize} {ins : ssa.SsaInstr}
    (h : mach_verify.cert.silent_row x i ins = .ok (.Ok ())) :
    silentRow (absFx x arch) i.val ins = true := by
  unfold mach_verify.cert.silent_row at h
  obtain ⟨dst, hdst, h⟩ := bind_ok_iff.mp h
  have hdst' := const_dst_ok hdst
  subst hdst'
  obtain ⟨isl, hisl, h⟩ := bind_ok_iff.mp h
  cases ins
  case Line =>
    simp at hisl; subst hisl
    simp only [if_true] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
    obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
    obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
    split at h
    · simp at h
    rename_i h23
    obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
    obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
    split at h
    · simp at h
    rename_i h45
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    cases o with
    | none => simp at h
    | some r =>
      simp only at h
      obtain ⟨ok1, hok1, h⟩ := bind_ok_iff.mp h
      split at h
      · rename_i hok
        subst hok
        obtain ⟨-, hlocs⟩ := silent_row_loop0_ok (arch := arch) asc (r2 := r) _ 0#usize true
          rfl hok1
        have t := silent_tail_ok (arch := arch) (ins := ssa.SsaInstr.Line _) hi1 hi2 hi3 h23 hi4 hi5 h45 ho
          (fun k hk => hlocs k hk (Nat.zero_le _))
        simp only [silentRow, isLine, Bool.true_or, Bool.true_and, t.1, t.2.1]
        exact t.2.2
      · simp at h
  all_goals (
    simp only [Result.ok.injEq] at hisl
    subst hisl
    simp only [Bool.false_eq_true, ↓reduceIte, constDst] at h)
  case ConstSmall | ConstAtom | ConstNil =>
    rw [if_neg (by simp [core.option.Option.is_none])] at h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i hb1t
      subst hb1t
      obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
      obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
      obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
      split at h
      · simp at h
      rename_i h23
      obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
      obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
      split at h
      · simp at h
      rename_i h45
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      cases o with
      | none => simp at h
      | some r =>
        simp only at h
        obtain ⟨ok1, hok1, h⟩ := bind_ok_iff.mp h
        split at h
        · rename_i hok
          subst hok
          obtain ⟨-, hlocs⟩ := silent_row_loop3_ok (arch := arch) asc (r2 := r) _ 0#usize true
            rfl hok1
          have t := silent_tail_ok (arch := arch) hi1 hi2 hi3 h23 hi4 hi5 h45 ho
            (fun k hk => hlocs k hk (Nat.zero_le _))
          have ct := const_typed_ok hb1
          simp only [silentRow, isLine, constDst, Option.isSome, Bool.false_or, absFx_f, ← ct,
            Bool.true_and, t.1, t.2.1]
          exact t.2.2
        · simp at h
    · simp at h
  all_goals (simp [core.option.Option.is_none] at h)

/-! ## `jump_row` -/

theorem u32_usize (a : U32) : (UScalar.cast .Usize a).val = a.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem src_eq_ok {a b : RSrc} {r : Bool}
    (h : mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq a b = .ok r) : r = decide (a = b) := by
  cases a <;> cases b <;>
    simp_all [mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq,
      mach_verify.cert.Src.read_discriminant, core.cmp.impls.PartialEqU8.eq,
      core.cmp.impls.PartialEqU64.eq, lift]

theorem getElem?_some {α} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    ∃ hi : i < l.length, l[i] = a := by
  rw [List.getElem?_eq_some_iff] at h; exact h

theorem arg_typed_ok {target j : Usize} {a : ssa.ValId} {b : Bool} {sb : ssa.SsaBlock}
    (hsb : x.f.blocks.val[target.val]? = some sb)
    (h : mach_verify.cert.arg_typed x target j a = .ok b) :
    b = argTyped (absFx x arch) sb.params.val j.val a := by
  unfold mach_verify.cert.arg_typed at h
  obtain ⟨sb', hsb', h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hsbv⟩ := vec_index_ok hsb'
  obtain ⟨_, hsbe⟩ := getElem?_some hsb
  have hsbq : sb' = sb := hsbv.trans hsbe
  rw [hsbq] at h
  simp only [alloc.vec.Vec.len] at h
  split at h
  · rename_i hge
    simp only [Result.ok.injEq] at h
    subst h
    have : sb.params.val[j.val]? = none := List.getElem?_eq_none (by scalar_tac)
    simp only [argTyped, this]
  · rename_i hlt
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨hpl, hpv⟩ := vec_index_ok hp
    subst hpv
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := ty_of_ok ho
    simp only [tyOf] at ho'
    subst ho'
    simp only [argTyped, List.getElem?_eq_getElem hpl, absFx_f]
    cases hv : x.f.val_types.val[a.val]? with
    | none => simp [hv] at h; simp [h]
    | some t =>
      simp only [hv] at h ⊢
      obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
      have ho1' := ty_of_ok ho1
      simp only [tyOf] at ho1'
      subst ho1'
      have := opt_valtype_eq_ok h
      rw [this]
      congr

theorem jump_loc_ok_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i target k m : Usize}
    {args : Slice ssa.ValId} {e : RLoc} {sb : ssa.SsaBlock}
    (hsb : x.f.blocks.val[target.val]? = some sb)
    (hsmall : sb.params.val.length < 4294967295)
    (h : mach_verify.cert.jump_loc_ok x i target k m args e = .ok true) :
    jumpLocOk (absFx x arch) i.val k.val m.val sb.params.val args.val (locAbs e) = true := by
  unfold mach_verify.cert.jump_loc_ok at h
  obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
  have hs' := src_of_vloc_ok hs
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := src_ok_ok hb
  split at h
  · rename_i hbt
    subst hbt
    obtain ⟨src, hsrc, h⟩ := bind_ok_iff.mp h
    have hsrc' := msrc_ok (arch := arch) ar hsrc
    obtain ⟨sb', hsb', h⟩ := bind_ok_iff.mp h
    obtain ⟨_, hsbv⟩ := vec_index_ok hsb'
    obtain ⟨_, hsbe⟩ := getElem?_some hsb
    have hsbq : sb' = sb := hsbv.trans hsbe
    rw [hsbq] at h
    obtain ⟨at', hat, h⟩ := bind_ok_iff.mp h
    have hat' := index_of_ok (vs := alloc.vec.Vec.deref sb.params)
      (by simpa [alloc.vec.Vec.deref] using hsmall) hat
    have hat2 : opt at'.val = indexOf sb.params.val e.id := by
      simpa [alloc.vec.Vec.deref] using hat'
    simp only [jumpLocOk, locAbs]
    simp only [show (locAbs e).loc = vlocAbs e.loc from rfl, ← hs', absFx_frame, absFx_save, ← hb',
      Bool.true_and]
    split at h
    · rename_i hnone
      have hidx : indexOf sb.params.val e.id = none := by
        rw [← hat2, hnone]; simp [opt, mach_verify.cert.NONE, NONE]; try rfl
      rw [hidx]
      simp only
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      have ho' := loc_ok' (arch := arch) asc ho
      cases o with
      | none => simp at h
      | some l =>
        simp only at h
        obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
        have hs2' := src_of_vloc_ok hs2
        have := src_eq_ok h
        simp at ho'
        rw [← ho']
        simp only [decide_eq_true_eq]
        rw [← hsrc', ← hs2']
        have e1 : src = s2 := by simpa using this
        rw [e1]
    · rename_i hnn
      have hidx : indexOf sb.params.val e.id = some at'.val := by
        rw [← hat2]; simp [opt]; intro hc; apply hnn
        apply (UScalar.eq_equiv _ _).mpr; simp [mach_verify.cert.NONE]; simpa [NONE, U32.rMax] using hc
      rw [hidx]
      simp only
      obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
      simp only [lift, Result.ok.injEq] at hi1
      subst hi1
      dsimp only at h
      split at h
      · rename_i hlt
        obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
        simp only [lift, Result.ok.injEq] at hi3
        subst hi3
        obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
        obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
        subst hvv
        rw [u32_usize] at hvl
        simp only [List.getElem?_eq_getElem (by simpa [u32_usize] using hvl)]
        obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
        have ho' := loc_ok' (arch := arch) asc ho
        cases o with
        | none => simp at h
        | some l =>
          simp only at h
          obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
          have hs2' := src_of_vloc_ok hs2
          have := src_eq_ok h
          simp at ho'
          try simp only [u32_usize] at ho'
          rw [← ho']
          simp only [decide_eq_true_eq]
          rw [← hsrc', ← hs2']
          have e1 : src = s2 := by simpa using this
          rw [e1]
      · simp at h
  · simp at h

theorem u32_lt_of_not_ge {a b : U32} (h : ¬ a ≥ b) : a.val < b.val := by scalar_tac

theorem usize_ne_val {a b : Usize} (h : ¬ a = b) : a.val ≠ b.val :=
  fun c => h (UScalar.eq_of_val_eq c)

private theorem is_label_op_ok {mo : mach.MachOp} {b : Bool} (h : mach_verify.cert.is_label mo = .ok b) :
    b = isLabelOp mo := by
  cases mo <;> simp only [mach_verify.cert.is_label, isLabelOp, Result.ok.injEq] at h ⊢ <;>
    exact h.symm

theorem skip_labels_loop_false {ops : Slice mach.MachOp} {i e : Usize}
    (h : mach_verify.cert.skip_labels_loop ops i false = .ok e) : e = i := by
  rw [mach_verify.cert.skip_labels_loop] at h
  split at h
  · exact (Result.ok_injective h).symm
  · exact (Result.ok_injective h).symm

theorem skip_labels_loop_ok {ops : Slice mach.MachOp} :
    ∀ n (i : Usize) (run : Bool) (e : Usize), ops.val.length - i.val = n →
      mach_verify.cert.skip_labels_loop ops i run = .ok e →
      e.val = if run then skipLabels ops.val i.val else i.val := by
  intro n
  induction n with
  | zero =>
    intro i run e hn h
    rw [mach_verify.cert.skip_labels_loop] at h
    split at h
    · rename_i hi; have : i.val < ops.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; rw [h']
      have hge : ¬ i.val < ops.val.length := by omega
      cases run
      · rfl
      · simp only [if_true]; rw [skipLabels, dif_neg hge]
  | succ n ih =>
    intro i run e hn h
    rw [mach_verify.cert.skip_labels_loop] at h
    split at h
    · rename_i hi
      have hi' : i.val < ops.val.length := by simpa [Slice.len] using hi
      split at h
      · rename_i hrun
        subst hrun
        obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
        obtain ⟨_, hmo'⟩ := slice_index_ok' hmo
        obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
        have hb' := is_label_op_ok hb
        simp only [if_true]
        rw [skipLabels, dif_pos hi', ← hmo', ← hb']
        split at h
        · rename_i hbt
          obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
          have hi2v := add_one_ok hi2
          have r := ih i2 true e (by omega) h
          simp only [if_true] at r
          rw [r, hi2v, if_pos hbt]
        · rename_i hbt
          rw [skip_labels_loop_false h, if_neg hbt]
      · rename_i hrun
        have h' := (Result.ok_injective h).symm; rw [h']
        simp [hrun]
    · rename_i hi; have : ¬ i.val < ops.val.length := by simpa [Slice.len] using hi
      omega

theorem skip_labels_ok {ops : Slice mach.MachOp} {k : Usize} {e : Usize}
    (h : mach_verify.cert.skip_labels ops k = .ok e) : e.val = skipLabels ops.val k.val := by
  unfold mach_verify.cert.skip_labels at h
  have := skip_labels_loop_ok _ k true e rfl h
  simpa using this

theorem edge_ops_ok {p kt : Usize} {o : Option Bool}
    (h : mach_verify.cert.edge_ops x p kt = .ok o) :
    o = edgeOpsB x.mf.ops.val (absFx x arch).labels p.val kt.val := by
  unfold mach_verify.cert.edge_ops at h
  unfold edgeOpsB
  split at h
  · rename_i he
    subst he
    simp only [Result.ok.injEq] at h
    simp [← h]
  · rename_i hne
    rw [if_neg (usize_ne_val hne)]
    obtain ⟨op, hop, h⟩ := bind_ok_iff.mp h
    have hop' := op_ok hop
    rw [← hop']
    cases op with
    | none => simp only [Result.ok.injEq] at h; simp [← h]
    | some mo =>
      cases mo
      case Label l =>
        simp only at h ⊢
        obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
        have hiv : i.val = skipLabels x.mf.ops.val p.val := by
          simpa [alloc.vec.Vec.deref] using skip_labels_ok hi
        split at h
        · rename_i hk
          subst hk
          simp only [Result.ok.injEq] at h
          simp [← h, hiv]
        · rename_i hk
          simp only [Result.ok.injEq] at h
          rw [if_neg (by rw [← hiv]; exact usize_ne_val hk)]
          exact h.symm
      case Jmp l =>
        simp only at h ⊢
        obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
        have hq' := label_pos_ok (arch := arch) hq
        rw [← hq']
        split at h
        · rename_i hqn
          have hqn' : q.val ≠ NONE := by
            intro c; simp [mach_verify.cert.NONE] at hqn; apply hqn
            simpa [NONE, U32.rMax] using c
          rw [if_pos hqn']
          simp only [lift, bind_ok] at h
          obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
          have ho1' := op_ok ho1
          rw [u32_usize] at ho1'
          rw [← ho1']
          cases o1 with
          | none => simp at h; simp [← h]
          | some mo1 =>
            cases mo1
            case Label l1 =>
              simp only [bind_ok, ↓reduceIte] at h ⊢
              obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
              have hiv : i2.val = skipLabels x.mf.ops.val q.val := by
                simpa [alloc.vec.Vec.deref, u32_usize] using skip_labels_ok hi2
              split at h
              · rename_i hk
                subst hk
                simp only [Result.ok.injEq] at h
                simp [← h, hiv]
              · rename_i hk
                simp only [Result.ok.injEq] at h
                rw [if_neg (by rw [← hiv]; exact usize_ne_val hk)]
                exact h.symm
            all_goals (simp at h ⊢ <;> first | (subst h; rfl) | simp [← h] | skip)
        · rename_i hqn
          have hq0 : q = mach_verify.cert.NONE := UScalar.eq_of_val_eq (by simpa using hqn)
          have hqn' : q.val = NONE := by
            rw [hq0]; simp [mach_verify.cert.NONE, NONE]; try rfl
          simp only [Result.ok.injEq] at h
          simp [hqn', ← h]
      all_goals (simp at h ⊢ <;> first | (subst h; rfl) | simp [← h] | skip)

/-- `jump_row`'s typed-argument loop. -/
theorem jump_typed_loop {target : Usize} {args : Slice ssa.ValId} {sb : ssa.SsaBlock}
    (hsb : x.f.blocks.val[target.val]? = some sb) :
    ∀ j typed, mach_verify.cert.jump_row_loop0 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf x.frame x.save
      x.label_at x.block_row x.cert target args j typed = .ok true →
      typed = true ∧ ∀ k, j.val ≤ k → k < args.val.length →
        (match args.val[k]? with
          | some a => argTyped (absFx x arch) sb.params.val k a
          | none => false) = true := by
  apply loop_all_of args.val.length _ (fun j typed => mach_verify.cert.jump_row_loop0 x.a x.f.id
      x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv x.f.param_types x.f.ret_types x.f.blocks
      x.f.val_types x.mf x.frame x.save x.label_at x.block_row x.cert target args j typed)
  · intro j ok1 r hge h
    unfold mach_verify.cert.jump_row_loop0 at h
    simp only [Slice.len] at h
    rw [if_neg (by scalar_tac)] at h
    simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.jump_row_loop0 at h
    simp only [Slice.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, hvv⟩ := slice_index_ok' hvi
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    have hb' := arg_typed_ok (arch := arch) hsb hb
    obtain ⟨t1, ht1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, t1, add_one_ok hj1, h, fun ht => ?_⟩
    have hbt : b = true ∧ ok1 = true := by
      cases b
      · simp at ht1; subst ht1; simp at ht
      · simp at ht1; subst ht1; exact ⟨rfl, ht⟩
    refine ⟨hbt.2, ?_⟩
    rw [List.getElem?_eq_getElem (by scalar_tac), ← hvv]
    simp only
    rw [← hb', hbt.1]

/-- `jump_row`'s location loops (`loop1` and `loop2` are the same text). -/
theorem jump_locs_loop1 (ar : ArchRel x.a arch) (asc : RowsAscending x) {i target k m : Usize}
    {args : Slice ssa.ValId} {sb : ssa.SsaBlock} {r2 : RRow}
    (hsb : x.f.blocks.val[target.val]? = some sb) (hsmall : sb.params.val.length < 4294967295) :
    ∀ j ok1, mach_verify.cert.jump_row_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert i target args
      k m r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        jumpLocOk (absFx x arch) i.val k.val m.val sb.params.val args.val
          (locAbs r2.loc.val[q]) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length, jumpLocOk (absFx x arch) i.val k.val m.val
      sb.params.val args.val (locAbs r2.loc.val[q]) = true)
    (fun j ok1 => mach_verify.cert.jump_row_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert i target args
      k m r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.jump_row_loop1 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.jump_row_loop1 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨le, hle, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hlv⟩ := vec_index_ok hle
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      have hbt : b = true ∧ ok1 = true := by
        cases b
        · simp at ho2; subst ho2; simp at ht
        · simp at ho2; subst ho2; exact ⟨rfl, ht⟩
      obtain ⟨hbt, hok⟩ := hbt
      subst hbt
      refine ⟨hok, fun hq => ?_⟩
      rw [← hlv]
      exact jump_loc_ok_ok ar asc hsb hsmall hb)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

/-- `jump_row_loop2`: the same text as `loop1`. -/
theorem jump_locs_loop2 (ar : ArchRel x.a arch) (asc : RowsAscending x) {i target k m : Usize}
    {args : Slice ssa.ValId} {sb : ssa.SsaBlock} {r2 : RRow}
    (hsb : x.f.blocks.val[target.val]? = some sb) (hsmall : sb.params.val.length < 4294967295) :
    ∀ j ok1, mach_verify.cert.jump_row_loop2 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert i target args
      k m r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        jumpLocOk (absFx x arch) i.val k.val m.val sb.params.val args.val
          (locAbs r2.loc.val[q]) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length, jumpLocOk (absFx x arch) i.val k.val m.val
      sb.params.val args.val (locAbs r2.loc.val[q]) = true)
    (fun j ok1 => mach_verify.cert.jump_row_loop2 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert i target args
      k m r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.jump_row_loop2 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.jump_row_loop2 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨le, hle, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hlv⟩ := vec_index_ok hle
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      have hbt : b = true ∧ ok1 = true := by
        cases b
        · simp at ho2; subst ho2; simp at ht
        · simp at ho2; subst ho2; exact ⟨rfl, ht⟩
      obtain ⟨hbt, hok⟩ := hbt
      subst hbt
      refine ⟨hok, fun hq => ?_⟩
      rw [← hlv]
      exact jump_loc_ok_ok ar asc hsb hsmall hb)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

set_option maxHeartbeats 1000000 in
theorem jump_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i target : Usize}
    {args : Slice ssa.ValId}
    (h : mach_verify.cert.jump_row x i target args = .ok (.Ok ())) :
    ∃ tblk tr0, x.f.blocks.val[target.val]? = some tblk ∧
      (absFx x arch).blockRow[target.val]? = some tr0 ∧
      jumpRow (absFx x arch) i.val tblk.params.val args.val tr0 = true := by
  unfold mach_verify.cert.jump_row at h
  dsimp only at h
  by_cases htlt : target ≥ alloc.vec.Vec.len x.f.blocks
  · rw [if_pos htlt] at h; exact absurd h (by simp)
  rw [if_neg htlt] at h
  obtain ⟨sb, hsb, h⟩ := bind_ok_iff.mp h
  obtain ⟨htl, hsbv⟩ := vec_index_ok hsb
  have hsbo : x.f.blocks.val[target.val]? = some sb := by rw [hsbv]; simp
  simp only [alloc.vec.Vec.len, Slice.len] at h
  split at h
  · simp at h
  rename_i hlen
  try simp only [lift, bind_ok] at h
  split at h
  · simp at h
  rename_i hnone
  have hcast : (UScalar.cast .Usize mach_verify.cert.NONE : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [none_val]; simp [NONE]; scalar_tac),
      none_val]; rfl
  have hsm : sb.params.val.length < 4294967295 := by
    have := hnone
    simp only [ge_iff_le, not_le, UScalar.lt_equiv, hcast] at this
    simpa using this
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := nodup_ok hb
  split at h
  swap
  · simp at h
  rename_i hbt
  obtain ⟨typed, htyped, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  rename_i htt
  subst htt
  have htyp := (jump_typed_loop (arch := arch) hsbo 0#usize true htyped).2
  obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
  obtain ⟨hbr, hi4v⟩ := vec_index_ok hi4
  try simp only [lift, bind_ok] at h
  obtain ⟨kt, hkt, h⟩ := bind_ok_iff.mp h
  have hkt' := op_at_ok (arch := arch) hkt
  rw [u32_usize] at hkt'
  split at h
  · simp at h
  rename_i hktn
  try simp only [lift, bind_ok] at h
  obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
  have hi5' := op_at_ok (arch := arch) hi5
  try simp only [lift, bind_ok] at h
  obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
  have hmend' := moves_end_ok hmend
  obtain ⟨e0, he0, h⟩ := bind_ok_iff.mp h
  have he0' := edge_ops_ok (arch := arch) he0
  obtain ⟨inr, hinr, h⟩ := bind_ok_iff.mp h
  obtain ⟨fall, hfall, h⟩ := bind_ok_iff.mp h
  obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
  obtain ⟨edge, hedge, h⟩ := bind_ok_iff.mp h
  cases edge with
  | none => simp at h
  | some ed =>
  simp only at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := moves_ok_ok ar hb1
  split at h
  swap
  · simp at h
  rename_i hb1t
  subst hb1t
  obtain ⟨emp, hemp, h⟩ := bind_ok_iff.mp h
  have hk : (UScalar.cast .Usize i5 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi5'
  have hkt1 : (UScalar.cast .Usize kt : Usize).val = (absFx x arch).opAtR i4.val := by
    rw [u32_usize]; exact hkt'
  have hmv : mend.val = movesEnd x.mf.ops.val (UScalar.cast .Usize i5 : Usize).val := by
    simpa [alloc.vec.Vec.deref] using hmend'
  have hjm : jumpM (absFx x arch) ((absFx x arch).opAtR i.val) ((absFx x arch).opAtR i4.val) =
      some m.val := by
    unfold jumpM
    rw [← hk, ← hkt1, absFx_ops, ← hmv, ← he0']
    cases e0 with
    | some e =>
      simp at hfall; subst hfall
      simp at hm; subst hm; rfl
    | none =>
      simp at hfall; subst hfall
      cases hinr' : inr
      · simp [hinr'] at hedge
      · simp [hinr'] at hm hinr
        subst hm
        obtain ⟨h1, h2⟩ := hinr
        simp only [u32_usize]
        rw [if_pos ⟨by scalar_tac, by scalar_tac⟩]
  have hlen' : sb.params.val.length = args.val.length := by
    simp at hlen; scalar_tac
  have hnd : nodupB sb.params.val = true := by
    rw [hbt] at hb'; simpa [alloc.vec.Vec.deref] using hb'.symm
  have hall : (List.range args.val.length).all (fun j => match args.val[j]? with
      | some a => argTyped (absFx x arch) sb.params.val j a
      | none => false) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro j hj
    exact htyp j (Nat.zero_le _) hj
  have hktn' : (absFx x arch).opAtR i4.val ≠ NONE := by
    rw [← hkt']; intro c; apply hktn
    apply UScalar.eq_of_val_eq; simpa [mach_verify.cert.NONE, NONE, U32.rMax] using c
  have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val) m.val = true := by
    rw [← hk]; exact hb1'.symm
  refine ⟨sb, i4.val, hsbo, ?_, ?_⟩
  · simp [hi4v, List.getElem?_eq_getElem hbr]
  simp only [jumpRow, hlen', decide_true, hnd, hall, hktn', ne_eq, not_false_eq_true,
    Bool.true_and, hjm, hmo]
  split at h
  · rename_i hempt
    subst hempt
    obtain ⟨i6, hi6, h⟩ := bind_ok_iff.mp h
    obtain ⟨i7, hi7, h⟩ := bind_ok_iff.mp h
    split at h
    · simp at h
    rename_i hr67
    have hr6 := rank_ok (arch := arch) hi6
    have hr7 := rank_ok (arch := arch) hi7
    rw [u32_usize] at hr6
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := row_ok (arch := arch) ho
    rw [u32_usize] at ho'
    cases o with
    | none => simp at h
    | some r =>
      simp only at h
      obtain ⟨ok1, hok1, h⟩ := bind_ok_iff.mp h
      split at h
      swap
      · simp at h
      rename_i hok
      subst hok
      have hl := (jump_locs_loop1 (arch := arch) ar asc hsbo hsm 0#usize true hok1).2
      have hrank : (absFx x arch).rank i4.val < (absFx x arch).rank i.val := by
        rw [← hr6, ← hr7]
        exact u32_lt_of_not_ge hr67
      simp only [hrank, decide_true, Bool.or_true, Bool.true_and]
      have hrow : (absFx x arch).row i4.val = some (rowAbs r) := by rw [← ho']; rfl
      rw [hrow]
      simp only [rowAbs, List.all_map, Bool.and_eq_true]
      refine ⟨⟨hall, trivial⟩, ?_⟩
      rw [List.all_eq_true]
      intro e he
      simp only [Function.comp_apply]
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he
      rw [← hk]; exact hl q (Nat.zero_le _) hq
  · rename_i hempf
    have hne : ¬ (m.val = (absFx x arch).opAtR i.val ∧
        (absFx x arch).opAtR i4.val = (absFx x arch).opAtR i.val) := by
      rintro ⟨h1, h2⟩
      apply hempf
      rw [← hk] at h1 h2; rw [← hkt1] at h2
      have e1 : m = UScalar.cast .Usize i5 := UScalar.eq_of_val_eq h1
      have e2 : (UScalar.cast .Usize kt : Usize) = UScalar.cast .Usize i5 := UScalar.eq_of_val_eq h2
      subst e1
      simp at hemp; simp [e2] at hemp; exact hemp
    simp only [hne, decide_false, Bool.not_false, Bool.true_or, Bool.true_and]
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := row_ok (arch := arch) ho
    rw [u32_usize] at ho'
    cases o with
    | none => simp at h
    | some r =>
      simp only at h
      obtain ⟨ok1, hok1, h⟩ := bind_ok_iff.mp h
      split at h
      swap
      · simp at h
      rename_i hok
      subst hok
      have hl := (jump_locs_loop2 (arch := arch) ar asc hsbo hsm 0#usize true hok1).2
      have hrow : (absFx x arch).row i4.val = some (rowAbs r) := by rw [← ho']; rfl
      rw [hrow]
      simp only [rowAbs, List.all_map, Bool.and_eq_true]
      refine ⟨⟨hall, trivial⟩, ?_⟩
      rw [List.all_eq_true]
      intro e he
      simp only [Function.comp_apply]
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he
      rw [← hk]; exact hl q (Nat.zero_le _) hq

/-! ## `return_row` -/

theorem return_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i : Usize}
    {vs : Slice ssa.ValId}
    (h : mach_verify.cert.return_row x i vs = .ok (.Ok ())) :
    returnRow (absFx x arch) i.val vs.val = true := by
  unfold mach_verify.cert.return_row at h
  simp only [Slice.len] at h
  split at h
  · simp at h
  rename_i hlen
  have hl1 : vs.val.length = 1 := by simp at hlen; scalar_tac
  obtain ⟨v, hv, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hvv⟩ := slice_index_ok' hv
  obtain ⟨v0, hv0⟩ : ∃ v0, vs.val = [v0] := by
    match hvs : vs.val, hl1 with
    | [v0], _ => exact ⟨v0, rfl⟩
  simp [hv0] at hvv
  subst hvv
  rw [hv0]
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := ty_is_ok (arch := arch) hb
  split at h
  swap
  · simp at h
  rename_i hbt
  subst hbt
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2' := op_at_ok (arch := arch) hi2
  try simp only [lift, bind_ok] at h
  obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
  have hmend' := moves_end_ok hmend
  have hk : (UScalar.cast .Usize i2 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi2'
  have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
    rw [← hk]; simpa [alloc.vec.Vec.deref] using hmend'
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := loc_ok' (arch := arch) asc ho
  cases o with
  | none => simp at h
  | some l =>
  simp only at h
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  have ho1' := exit_ops_ok (arch := arch) ho1
  cases o1 with
  | none => simp at h
  | some kr =>
  simp only at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := moves_ok_ok ar hb1
  split at h
  swap
  · simp at h
  rename_i hb1t
  subst hb1t
  obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
  have hs1' := msrc_ok ar hs1
  obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
  have hs2' := src_of_vloc_ok hs2
  obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
  have hb2' := src_eq_ok hb2
  split at h
  swap
  · simp at h
  rename_i hb2t
  subst hb2t
  obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
  have ho2' := op_ok ho2
  obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  rename_i hb3t
  subst hb3t
  have hret : x.mf.ops.val[kr.val]? = some .Ret := by
    rw [← ho2']
    cases o2 with
    | none => simp at hb3
    | some mo => cases mo <;> simp at hb3 <;> rfl
  have hloc : (absFx x arch).loc i.val v = some (vlocAbs l) := by rw [← ho']; rfl
  have hex : (absFx x arch).exitOps (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) =
      some kr.val := by rw [← hmv, ← ho1']; rfl
  have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
      (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) = true := by
    have := hb1'.symm; rwa [hk, hmv] at this
  have hms : (absFx x arch).msrc ((absFx x arch).opAtR i.val)
      (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) (.reg (absFx x arch).arch.retReg) =
      Src.ofVLoc (vlocAbs l) := by
    have e12 : s1 = s2 := by simpa using hb2'.symm
    rw [← hs2', ← e12, hs1', hk, hmv]
    simp [srcAbs, ar.ret]
    try rfl
  simp only [returnRow, ← hb', hloc, hex, absFx_ops, hmo, hms, hret, decide_true, Bool.true_and]

/-! ## `raise_row` -/


theorem ra_frame_ok (ar : ArchRel x.a arch) {b : Bool}
    (h : mach_verify.cert.ra_frame x = .ok b) : b = (absFx x arch).raFrame := by
  unfold mach_verify.cert.ra_frame at h
  simp only [Fx.raFrame, absFx_arch, absFx_frame]
  rcases ar.ra with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos (UScalar.eq_of_val_eq (by simpa [mach_verify.cert.NO_REG, U8.rMax] using h1))] at h
    simp at h; simp [h2, ← h]
  · rw [if_neg (fun c => h1 (by rw [c]; simp [mach_verify.cert.NO_REG]; rfl))] at h
    simp at h; subst h; simp only [h2, Option.isNone_some, Bool.false_or]
    by_cases hz : x.frame.val = 0
    · have : x.frame = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
      simp [this, hz]
    · have : x.frame ≠ 0#u64 := fun c => hz (by rw [c]; rfl)
      have e1 : (x.frame == 0#u64) = false := by simpa using this
      have e2 : (x.frame.val == 0) = false := by simpa using hz
      simp only [bne, e1, e2]

theorem tnv_bv : (BeamcCore.MachVerify.abi.TERM_THE_NON_VALUE : U64).bv = MachEv.theNonValue := by
  unfold BeamcCore.MachVerify.abi.TERM_THE_NON_VALUE; rfl

theorem rt_align_ok' (ar : ArchRel x.a arch) {n : U32}
    (h : mach_verify.cert.rt_align x.a = .ok n) : n.val = (absFx x arch).rtAlign := by
  unfold mach_verify.cert.rt_align at h
  simp only [Fx.rtAlign, absFx_arch, ← ar.raPush]
  split at h <;> simp at h <;> subst h
  · rename_i he; simp [he]
  · rename_i he
    rw [if_neg (fun c => he (UScalar.eq_of_val_eq (by simpa using c)))]
    rfl

theorem u64_range {c : U64} (h1 : ¬ c < 1#u64) (h3 : ¬ c > 3#u64) : 1 ≤ c.val ∧ c.val ≤ 3 := by
  constructor <;> scalar_tac

set_option maxHeartbeats 1000000 in
theorem raise_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i : Usize} {cls : U64}
    {reason : ssa.ValId}
    (h : mach_verify.cert.raise_row x i cls reason = .ok (.Ok ())) :
    raiseRow (absFx x arch) i.val cls.val reason = true := by
  unfold mach_verify.cert.raise_row at h
  by_cases hc1 : cls < 1#u64
  · rw [if_pos hc1] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hc1] at h
  by_cases hc3 : cls > 3#u64
  · rw [if_pos hc3] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hc3] at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := ty_is_ok (arch := arch) hb
  cases b
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := ra_frame_ok ar hb1
  cases b1
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1' := op_at_ok (arch := arch) hi1
  try simp only [lift, bind_ok] at h
  obtain ⟨pe, hpe, h⟩ := bind_ok_iff.mp h
  have hpe' := moves_end_ok hpe
  have hk : (UScalar.cast .Usize i1 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi1'
  have hpv : pe.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
    rw [← hk]; simpa [alloc.vec.Vec.deref] using hpe'
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  cases o with
  | none => simp at h
  | some mo =>
  cases mo
  case CallRt rs sp =>
    cases rs
    case Raise =>
      simp only at h
      obtain ⟨post, hpost, h⟩ := bind_ok_iff.mp h
      have hpostv := add_one_ok hpost
      obtain ⟨poste, hposte, h⟩ := bind_ok_iff.mp h
      have hposte' : poste.val = movesEnd x.mf.ops.val post.val := by
        simpa [alloc.vec.Vec.deref] using moves_end_ok hposte
      obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
      have ho1' := op_ok ho1
      obtain ⟨⟨tl, tle⟩, htl, h⟩ := bind_ok_iff.mp h
      have htail : (absFx x arch).tailOf poste.val = (tl.val, tle.val) := by
        unfold Fx.tailOf
        rw [absFx_ops, ← ho1']
        cases o1 with
        | none => simp at htl; obtain ⟨rfl, rfl⟩ := htl; rfl
        | some mo1 =>
          cases mo1
          case Jmp l =>
            simp only at htl ⊢
            obtain ⟨q, hq, htl⟩ := bind_ok_iff.mp htl
            have hq' := label_pos_ok (arch := arch) hq
            rw [← hq']
            by_cases hqn : q = mach_verify.cert.NONE
            · have hqv : q.val = NONE := by rw [hqn]; simp [mach_verify.cert.NONE, NONE]; try rfl
              rw [if_neg (by simp [hqn])] at htl
              simp at htl; obtain ⟨rfl, rfl⟩ := htl
              simp [hqv]
            · have hqv : q.val ≠ NONE := by
                intro c; apply hqn; apply UScalar.eq_of_val_eq
                simpa [mach_verify.cert.NONE, NONE, U32.rMax] using c
              rw [if_pos (by simpa using hqn)] at htl
              rw [if_pos hqv]
              try simp only [lift, bind_ok] at htl
              obtain ⟨o2, ho2, htl⟩ := bind_ok_iff.mp htl
              have ho2' := op_ok ho2
              rw [u32_usize] at ho2'
              rw [← ho2']
              cases o2 with
              | none => simp at htl; obtain ⟨rfl, rfl⟩ := htl; rfl
              | some mo2 =>
                cases mo2
                case Label l2 =>
                  simp only [bind_ok, ↓reduceIte] at htl ⊢
                  obtain ⟨t, ht, htl⟩ := bind_ok_iff.mp htl
                  have htv := add_one_ok ht
                  rw [u32_usize] at htv
                  obtain ⟨te, hte, htl⟩ := bind_ok_iff.mp htl
                  have hte' : te.val = movesEnd x.mf.ops.val t.val := by
                    simpa [alloc.vec.Vec.deref] using moves_end_ok hte
                  simp at htl; obtain ⟨rfl, rfl⟩ := htl
                  rw [hte', htv]
                all_goals (simp at htl ⊢; obtain ⟨rfl, rfl⟩ := htl; trivial)
          all_goals (simp at htl ⊢; obtain ⟨rfl, rfl⟩ := htl; trivial)
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      have ho2' := exit_ops_ok (arch := arch) ho2
      cases o2 with
      | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      | some kret =>
      simp only at h
      obtain ⟨o3, ho3, h⟩ := bind_ok_iff.mp h
      have ho3' := loc_ok' (arch := arch) asc ho3
      cases o3 with
      | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      | some l =>
      simp only at h
      obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
      obtain ⟨ha1l, ha1v⟩ := vec_index_ok ha1
      obtain ⟨a2, ha2, h⟩ := bind_ok_iff.mp h
      obtain ⟨ha2l, ha2v⟩ := vec_index_ok ha2
      obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
      have hs2' := msrc_ok ar hs2
      obtain ⟨clsok, hclsok, h⟩ := bind_ok_iff.mp h
      have hclsok' := src_eq_ok hclsok
      obtain ⟨bt, hbt, h⟩ := bind_ok_iff.mp h
      have hbt' := msrc_ok ar hbt
      obtain ⟨bp, hbp, h⟩ := bind_ok_iff.mp h
      have hbp' := msrc_ok ar hbp
      obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
      have hb2' := src_eq_ok hb2
      obtain ⟨rok, hrok, h⟩ := bind_ok_iff.mp h
      obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
      have hb3' := moves_ok_ok ar hb3
      cases b3
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
      have hb4' := moves_ok_ok ar hb4
      cases b4
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
      have hb5' := moves_ok_ok ar hb5
      cases b5
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      obtain ⟨o4, ho4, h⟩ := bind_ok_iff.mp h
      have ho4' := op_ok ho4
      obtain ⟨b6, hb6, h⟩ := bind_ok_iff.mp h
      cases b6
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      have hret : x.mf.ops.val[kret.val]? = some .Ret := by
        rw [← ho4']
        cases o4 with
        | none => simp at hb6
        | some mo => cases mo <;> simp at hb6 <;> rfl
      cases clsok
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      obtain ⟨s3, hs3, h⟩ := bind_ok_iff.mp h
      have hs3' := msrc_ok ar hs3
      obtain ⟨s4, hs4, h⟩ := bind_ok_iff.mp h
      have hs4' := src_of_vloc_ok hs4
      obtain ⟨b7, hb7, h⟩ := bind_ok_iff.mp h
      have hb7' := src_eq_ok hb7
      cases b7
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      cases rok
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      rw [if_pos rfl] at h
      obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
      have hi2' := rt_align_ok' ar hi2
      obtain ⟨b8, hb8, h⟩ := bind_ok_iff.mp h
      have hb8' := call_cert_ok ar hb8
      cases b8
      · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
      -- assemble
      have hcls : 1 ≤ cls.val ∧ cls.val ≤ 3 := u64_range hc1 hc3
      have hreg : ∀ r : U8, srcAbs (.Reg r) = .reg r.val := fun _ => rfl
      have hca : arch.cArgs = x.a.c_args.val.map (·.val) := ar.cArgs.symm
      have hca1 : arch.cArgs[1]? = some a1.val := by
        rw [hca, ha1v]; simp [List.getElem?_eq_getElem ha1l]
        exact ⟨_, List.getElem?_eq_getElem ha1l, rfl⟩
      have hca2 : arch.cArgs[2]? = some a2.val := by
        rw [hca, ha2v]; simp [List.getElem?_eq_getElem ha2l]
        exact ⟨_, List.getElem?_eq_getElem ha2l, rfl⟩
      have hloc : (absFx x arch).loc i.val reason = some (vlocAbs l) := by rw [← ho3']; rfl
      have hex : (absFx x arch).exitOps tle.val = some kret.val := by rw [← ho2']; rfl
      have hTNV : srcAbs (.Imm BeamcCore.MachVerify.abi.TERM_THE_NON_VALUE) = .imm theNonValue := by
        simp [srcAbs, tnv_bv]
      have hRET : srcAbs (.Reg x.a.ret) = .reg arch.retReg := by simp [srcAbs, ar.ret]
      have hm1 : (absFx x arch).movesOk ((absFx x arch).opAtR i.val) pe.val = true := by
        rw [← hk]; exact hb3'.symm
      have hcc : (absFx x arch).callCert pe.val (absFx x arch).rtAlign = true := by
        rw [← hi2']; exact hb8'.symm
      have hclsd : (absFx x arch).msrc ((absFx x arch).opAtR i.val) pe.val (.reg a1.val) =
          .imm (BitVec.ofNat 64 cls.val) := by
        have e : s2 = .Imm cls := by simpa using hclsok'.symm
        rw [e] at hs2'
        rw [← hk, ← hreg, ← hs2']
        simp [srcAbs]
      have ha2d : (absFx x arch).msrc ((absFx x arch).opAtR i.val) pe.val (.reg a2.val) =
          Src.ofVLoc (vlocAbs l) := by
        have e : s3 = s4 := by simpa using hb7'.symm
        rw [← hk, ← hreg, ← hs3', e, hs4']
      have hretok : raiseRetOk (absFx x arch) post.val poste.val tl.val tle.val = true := by
        unfold raiseRetOk
        simp only [absFx_arch, ← hRET, ← hbt', ← hbp', ← hTNV]
        cases b2
        · rw [if_neg (by decide)] at hrok
          obtain ⟨c3, hc3', hrok⟩ := bind_ok_iff.mp hrok
          have e3 := src_eq_ok hc3'
          cases c3
          · simp at hrok
          rw [if_pos rfl] at hrok
          have e3' : bt = .Reg x.a.ret := by simpa using e3.symm
          obtain ⟨c4, hc4', hrok⟩ := bind_ok_iff.mp hrok
          have e4 := src_eq_ok hc4'
          cases c4
          · have e5 := src_eq_ok hrok
            have e5' : bp = .Imm BeamcCore.MachVerify.abi.TERM_THE_NON_VALUE := by simpa using e5.symm
            simp [e3', e5']
          · have e4' : bp = .Reg x.a.ret := by simpa using e4.symm
            simp [e3', e4']
        · have e2 : bt = .Imm BeamcCore.MachVerify.abi.TERM_THE_NON_VALUE := by
            simpa using hb2'.symm
          simp [e2]
      simp only [raiseRow, absFx_ops, ← hpv]
      simp only [← ho']
      simp only [show pe.val + 1 = post.val from hpostv.symm, ← hposte', htail, hex, hloc,
        absFx_arch, hca1, hca2, ← hb', ← hb1', hm1, hb4'.symm, hb5'.symm, hret, hclsd, ha2d,
        hretok, hcc, hcls, decide_true, Bool.true_and, Bool.and_true, and_self]
    all_goals (simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h)
  all_goals (simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h)

/-! ## `tail_direct_row` -/

/-- `Option<ValType> != Option<ValType>` (the derived `PartialEq`). -/
theorem opt_valtype_ne_ok {o o' : Option ssa.ValType} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      (BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption
        BeamcCore.MachVerify.ssa.ValType.Insts.CoreCmpPartialEqValType) o o' = .ok r) :
    r = !decide (o = o') := by
  simp only [core.cmp.PartialEq.ne.trait_default] at h
  unfold core.cmp.PartialEq.ne.default at h
  obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
  have := opt_valtype_eq_ok hq
  simp only [Result.ok.injEq] at h
  rw [← h, this]
  cases decide (o = o') <;> rfl

theorem entry_charged_ok {f : ssa.SsaFunction} {b : Bool}
    (h : mach_verify.linear.matcher.entry_charged f = .ok b) : b = entryCharged f := by
  unfold mach_verify.linear.matcher.entry_charged at h
  unfold entryCharged
  obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
  simp only [alloc.vec.Vec.is_empty, Result.ok.injEq] at he
  subst he
  by_cases hb : f.blocks.val.length = 0
  · rw [if_pos (by simp [alloc.vec.Vec.len] at *; scalar_tac)] at h
    simp at h
    rw [List.getElem?_eq_none (by omega)]
    simp [h]
  · rw [if_neg (by simp [alloc.vec.Vec.len] at *; scalar_tac)] at h
    obtain ⟨sb, hsb, h⟩ := bind_ok_iff.mp h
    obtain ⟨hl, hsbv⟩ := vec_index_ok hsb
    have e0 : f.blocks.val[0]? = some sb := by rw [hsbv]; simp [List.getElem?_eq_getElem hl]
    rw [e0]
    simp only
    obtain ⟨e2, he2, h⟩ := bind_ok_iff.mp h
    simp only [alloc.vec.Vec.is_empty, Result.ok.injEq] at he2
    subst he2
    by_cases hi : sb.instrs.val.length = 0
    · rw [if_pos (by simp [alloc.vec.Vec.len] at *; scalar_tac)] at h
      simp at h
      rw [List.getElem?_eq_none (by omega)]
      simp [h]
    · rw [if_neg (by simp [alloc.vec.Vec.len] at *; scalar_tac)] at h
      obtain ⟨si, hsi, h⟩ := bind_ok_iff.mp h
      obtain ⟨hl2, hsiv⟩ := vec_index_ok hsi
      have e1 : sb.instrs.val[0]? = some si := by rw [hsiv]; simp [List.getElem?_eq_getElem hl2]
      rw [e1]
      cases si <;> simp at h ⊢ <;> try (subst h; rfl)

theorem tail_typed_loop {args : Slice ssa.ValId} {cf : ssa.SsaFunction}
    {params : alloc.vec.Vec ssa.ValId} :
    ∀ j typed, mach_verify.cert.tail_direct_row_loop0 x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types args cf.id cf.mod_atom
      cf.fun_atom cf.arity cf.conv cf.param_types cf.ret_types cf.blocks cf.val_types params
      j typed = .ok true →
      typed = true ∧ ∀ k, j.val ≤ k → k < args.val.length →
        tailDirectTyped x.f cf args.val params.val k = true := by
  apply loop_all_of args.val.length _ (fun j typed => mach_verify.cert.tail_direct_row_loop0
      x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv x.f.param_types x.f.ret_types
      x.f.blocks x.f.val_types args cf.id cf.mod_atom cf.fun_atom cf.arity cf.conv
      cf.param_types cf.ret_types cf.blocks cf.val_types params j typed)
  · intro j ok1 r hge h
    unfold mach_verify.cert.tail_direct_row_loop0 at h
    simp only [Slice.len] at h
    rw [if_neg (by scalar_tac)] at h
    simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.tail_direct_row_loop0 at h
    simp only [Slice.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    obtain ⟨ta, hta, h⟩ := bind_ok_iff.mp h
    have hta' := ty_of_ok hta
    obtain ⟨t1, ht1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, t1, add_one_ok hj1, h, fun ht => ?_⟩
    cases hn : core.option.Option.is_none ta
    · rw [hn] at ht1
      simp only [Bool.false_eq_true, ↓reduceIte] at ht1
      obtain ⟨vi1, hvi1, ht1⟩ := bind_ok_iff.mp ht1
      obtain ⟨hpl, hpv⟩ := vec_index_ok hvi1
      obtain ⟨o, ho, ht1⟩ := bind_ok_iff.mp ht1
      have ho' := ty_of_ok ho
      obtain ⟨b1, hb1, ht1⟩ := bind_ok_iff.mp ht1
      have hb1' := opt_valtype_ne_ok hb1
      cases b1
      · simp at ht1; subst ht1
        refine ⟨ht, ?_⟩
        simp only [tailDirectTyped, List.getElem?_eq_getElem hvl, List.getElem?_eq_getElem hpl,
          ← hvv, ← hpv, ← hta', ← ho']
        have : ta = o := by simpa using hb1'
        subst this
        cases ta
        · simp [core.option.Option.is_none] at hn
        · simp
      · simp at ht1; subst ht1; simp at ht
    · rw [hn] at ht1; simp at ht1; subst ht1; simp at ht

theorem tail_args_loop1 (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k mend : Usize}
    {args : Slice ssa.ValId} :
    ∀ j ok1, mach_verify.cert.tail_direct_row_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
      x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert i args k mend j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → q < args.val.length →
        tailDirectArg (absFx x arch) i.val k.val mend.val args.val q = true := by
  apply loop_all_of args.val.length _ (fun j ok1 => mach_verify.cert.tail_direct_row_loop1 x.a x.f.id
      x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv x.f.param_types x.f.ret_types x.f.blocks
      x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets
      x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops x.mf.jump_tables
      x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at
      x.block_row x.cert i args k mend j ok1)
  · intro j ok1 r hge h
    unfold mach_verify.cert.tail_direct_row_loop1 at h
    simp only [Slice.len] at h
    rw [if_neg (by scalar_tac)] at h
    simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.tail_direct_row_loop1 at h
    simp only [Slice.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := loc_ok' (arch := arch) asc ho
    obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, a1, add_one_ok hj1, h, fun ht => ?_⟩
    cases here
    · simp at ha1; subst ha1; simp at ht
    simp at ha1; subst ha1
    refine ⟨ht, ?_⟩
    cases o with
    | none => simp at hhere
    | some l =>
      simp only at hhere
      obtain ⟨sq, hsq, hhere⟩ := bind_ok_iff.mp hhere
      have hsq' := arg_src_ok ar hsq
      obtain ⟨s1, hs1, hhere⟩ := bind_ok_iff.mp hhere
      have hs1' := msrc_ok ar hs1
      obtain ⟨s2, hs2, hhere⟩ := bind_ok_iff.mp hhere
      have hs2' := src_of_vloc_ok hs2
      have e := src_eq_ok hhere
      have e' : s1 = s2 := by simpa using e.symm
      have hloc : (absFx x arch).loc i.val vi = some (vlocAbs l) := by rw [← ho']; rfl
      simp only [tailDirectArg, List.getElem?_eq_getElem hvl, ← hvv, absFx_arch, hloc,
        decide_eq_true_eq]
      rw [← hs2', ← e', hs1', hsq']
      all_goals simp

theorem tail_typed_loop2 {args : Slice ssa.ValId} {cf : ssa.SsaFunction}
    {params : alloc.vec.Vec ssa.ValId} :
    ∀ j typed, mach_verify.cert.tail_direct_row_loop2 x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types args cf.id cf.mod_atom
      cf.fun_atom cf.arity cf.conv cf.param_types cf.ret_types cf.blocks cf.val_types params
      j typed = .ok true →
      typed = true ∧ ∀ k, j.val ≤ k → k < args.val.length →
        tailDirectTyped x.f cf args.val params.val k = true := by
  apply loop_all_of args.val.length _ (fun j typed => mach_verify.cert.tail_direct_row_loop2
      x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv x.f.param_types x.f.ret_types
      x.f.blocks x.f.val_types args cf.id cf.mod_atom cf.fun_atom cf.arity cf.conv
      cf.param_types cf.ret_types cf.blocks cf.val_types params j typed)
  · intro j ok1 r hge h
    unfold mach_verify.cert.tail_direct_row_loop2 at h
    simp only [Slice.len] at h
    rw [if_neg (by scalar_tac)] at h
    simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.tail_direct_row_loop2 at h
    simp only [Slice.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    obtain ⟨ta, hta, h⟩ := bind_ok_iff.mp h
    have hta' := ty_of_ok hta
    obtain ⟨t1, ht1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, t1, add_one_ok hj1, h, fun ht => ?_⟩
    cases hn : core.option.Option.is_none ta
    · rw [hn] at ht1
      simp only [Bool.false_eq_true, ↓reduceIte] at ht1
      obtain ⟨vi1, hvi1, ht1⟩ := bind_ok_iff.mp ht1
      obtain ⟨hpl, hpv⟩ := vec_index_ok hvi1
      obtain ⟨o, ho, ht1⟩ := bind_ok_iff.mp ht1
      have ho' := ty_of_ok ho
      obtain ⟨b1, hb1, ht1⟩ := bind_ok_iff.mp ht1
      have hb1' := opt_valtype_ne_ok hb1
      cases b1
      · simp at ht1; subst ht1
        refine ⟨ht, ?_⟩
        simp only [tailDirectTyped, List.getElem?_eq_getElem hvl, List.getElem?_eq_getElem hpl,
          ← hvv, ← hpv, ← hta', ← ho']
        have : ta = o := by simpa using hb1'
        subst this
        cases ta
        · simp [core.option.Option.is_none] at hn
        · simp
      · simp at ht1; subst ht1; simp at ht
    · rw [hn] at ht1; simp at ht1; subst ht1; simp at ht

theorem tail_args_loop3 (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k mend : Usize}
    {args : Slice ssa.ValId} :
    ∀ j ok1, mach_verify.cert.tail_direct_row_loop3 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
      x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert i args k mend j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → q < args.val.length →
        tailDirectArg (absFx x arch) i.val k.val mend.val args.val q = true := by
  apply loop_all_of args.val.length _ (fun j ok1 => mach_verify.cert.tail_direct_row_loop3 x.a x.f.id
      x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv x.f.param_types x.f.ret_types x.f.blocks
      x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets
      x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops x.mf.jump_tables
      x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at
      x.block_row x.cert i args k mend j ok1)
  · intro j ok1 r hge h
    unfold mach_verify.cert.tail_direct_row_loop3 at h
    simp only [Slice.len] at h
    rw [if_neg (by scalar_tac)] at h
    simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.tail_direct_row_loop3 at h
    simp only [Slice.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := loc_ok' (arch := arch) asc ho
    obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, a1, add_one_ok hj1, h, fun ht => ?_⟩
    cases here
    · simp at ha1; subst ha1; simp at ht
    simp at ha1; subst ha1
    refine ⟨ht, ?_⟩
    cases o with
    | none => simp at hhere
    | some l =>
      simp only at hhere
      obtain ⟨sq, hsq, hhere⟩ := bind_ok_iff.mp hhere
      have hsq' := arg_src_ok ar hsq
      obtain ⟨s1, hs1, hhere⟩ := bind_ok_iff.mp hhere
      have hs1' := msrc_ok ar hs1
      obtain ⟨s2, hs2, hhere⟩ := bind_ok_iff.mp hhere
      have hs2' := src_of_vloc_ok hs2
      have e := src_eq_ok hhere
      have e' : s1 = s2 := by simpa using e.symm
      have hloc : (absFx x arch).loc i.val vi = some (vlocAbs l) := by rw [← ho']; rfl
      simp only [tailDirectArg, List.getElem?_eq_getElem hvl, ← hvv, absFx_arch, hloc,
        decide_eq_true_eq]
      rw [← hs2', ← e', hs1', hsq']
      all_goals simp

theorem conv_ne_ok {c : ssa.CallConv}
    (h : core.cmp.PartialEq.ne.trait_default
      BeamcCore.MachVerify.ssa.CallConv.Insts.CoreCmpPartialEqCallConv c ssa.CallConv.Boxed =
        .ok false) : isBoxed c = true := by
  simp only [core.cmp.PartialEq.ne.trait_default] at h
  unfold core.cmp.PartialEq.ne.default at h
  cases c <;> simp_all [BeamcCore.MachVerify.ssa.CallConv.Insts.CoreCmpPartialEqCallConv,
    BeamcCore.MachVerify.ssa.CallConv.Insts.CoreCmpPartialEqCallConv.eq,
    read_discriminant, BeamcCore.Opt.ssa.CallConv.read_discriminant, isBoxed]

set_option maxHeartbeats 1000000 in
theorem tail_direct_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {i : Usize} {callee : U32}
    {args : Slice ssa.ValId}
    (h : mach_verify.cert.tail_direct_row x prog i callee args = .ok (.Ok ())) :
    tailDirectRow (absFx x arch) (prog.functions.val.map (·.ssa)) i.val callee.val args.val =
      true := by
  unfold mach_verify.cert.tail_direct_row at h
  simp only [lift, bind_ok, alloc.vec.Vec.len] at h
  by_cases hci : (UScalar.cast .Usize callee : Usize) ≥ Usize.ofNatCore prog.functions.val.length (by scalar_tac)
  · rw [if_pos hci] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hci] at h
  obtain ⟨lf, hlf, h⟩ := bind_ok_iff.mp h
  obtain ⟨hlfl, hlfv⟩ := vec_index_ok hlf
  have hcv := u32_usize callee
  have hfns : (prog.functions.val.map (·.ssa))[callee.val]? = some lf.ssa := by
    rw [← hcv, List.getElem?_map, List.getElem?_eq_getElem hlfl, ← hlfv]; rfl
  by_cases hid : lf.ssa.id = callee
  swap
  · rw [if_pos (by simp [hid])] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg (by simp [hid])] at h
  obtain ⟨bc, hbc, h⟩ := bind_ok_iff.mp h
  cases bc
  swap
  · rw [if_pos rfl] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg (by decide)] at h
  have hboxed : isBoxed lf.ssa.conv = true := conv_ne_ok hbc
  obtain ⟨be, hbe, h⟩ := bind_ok_iff.mp h
  simp only [alloc.vec.Vec.is_empty, Result.ok.injEq] at hbe
  subst hbe
  by_cases hne : lf.ssa.blocks.val.length = 0
  · rw [if_pos (by simp; exact List.eq_nil_of_length_eq_zero hne)] at h
    simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg (by simp; intro c; simp [c] at hne)] at h
  by_cases hce : callee = x.f.id
  · rw [if_pos hce] at h
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    have hb2' := entry_charged_ok hb2
    cases b2
    swap
    · rw [if_pos rfl] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_neg (by decide)] at h
    obtain ⟨sb, hsb, h⟩ := bind_ok_iff.mp h
    obtain ⟨hsbl, hsbv⟩ := vec_index_ok hsb
    have e0 : lf.ssa.blocks.val[0]? = some sb := by rw [hsbv]; simp [List.getElem?_eq_getElem hsbl]
    simp only [Slice.len, alloc.vec.Vec.len] at h
    by_cases hl1 : args.val.length = sb.params.val.length
    swap
    · rw [if_pos (by simp; scalar_tac)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_neg (by simp; scalar_tac)] at h
    have e256 : (BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS).val = 256 := by
      simp [BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS]
    by_cases hl2 : args.val.length ≤ 256
    swap
    · rw [if_pos (by have := e256; scalar_tac)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_neg (by have := e256; scalar_tac)] at h
    obtain ⟨typed, htyped, h⟩ := bind_ok_iff.mp h
    cases typed
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_pos rfl] at h
    have htyp := (tail_typed_loop (x := x) (cf := lf.ssa) 0#usize true htyped).2
    obtain ⟨i8, hi8, h⟩ := bind_ok_iff.mp h
    have hi8' := op_at_ok (arch := arch) hi8
    try simp only [lift, bind_ok] at h
    obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
    have hk : (UScalar.cast .Usize i8 : Usize).val = (absFx x arch).opAtR i.val := by
      rw [u32_usize]; exact hi8'
    have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
      rw [← hk]; simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := exit_ops_ok (arch := arch) ho
    cases o with
    | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    | some kt =>
    simp only at h
    obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
    have ho1' := op_ok ho1
    obtain ⟨jok, hjok, h⟩ := bind_ok_iff.mp h
    obtain ⟨aok, haok, h⟩ := bind_ok_iff.mp h
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    have hb3' := moves_ok_ok ar hb3
    cases b3
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_pos rfl] at h
    cases jok
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_pos rfl] at h
    cases aok
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    have hargs := (tail_args_loop1 (arch := arch) ar asc 0#usize true haok)
    have hjump : isTailJmpFunc (absFx x arch) kt.val callee.val = true := by
      unfold isTailJmpFunc
      rw [absFx_ops, ← ho1']
      cases o1 with
      | none => simp at hjok
      | some mo =>
        cases mo <;> simp at hjok ⊢
        exact hjok
    have hex : (absFx x arch).exitOps (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) =
        some kt.val := by rw [← hmv, ← ho']; rfl
    have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
        (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) = true := by
      rw [← hk]
      have e : movesEnd x.mf.ops.val (UScalar.cast .Usize i8 : Usize).val = mend.val := by
        rw [hk, hmv]
      rw [e]; exact hb3'.symm
    have hall1 : (List.range args.val.length).all (tailDirectTyped x.f lf.ssa args.val sb.params.val)
        = true := by
      simp only [List.all_eq_true, List.mem_range]; intro j hj; exact htyp j (Nat.zero_le _) hj
    have hall2 : (List.range args.val.length).all (tailDirectArg (absFx x arch) i.val
        ((absFx x arch).opAtR i.val) (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) args.val)
        = true := by
      simp only [List.all_eq_true, List.mem_range]; intro j hj
      have := hargs.2 j (Nat.zero_le _) hj
      rw [hk, hmv] at this; exact this

    simp only [tailDirectRow, hfns, e0, absFx_ops, hex, hjump, hmo, hall1, hall2, hboxed, absFx_arch,
      hid, hl1, hl2, ← hb2', decide_true, Bool.true_and, Bool.and_true, Bool.and_false,
      Bool.not_false, absFx_f]
    rw [← hl1]
    simp only [hall1, hall2, decide_eq_true hl2, Bool.and_true, Bool.true_and]
  · rw [if_neg hce] at h
    obtain ⟨sb, hsb, h⟩ := bind_ok_iff.mp h
    obtain ⟨hsbl, hsbv⟩ := vec_index_ok hsb
    have e0 : lf.ssa.blocks.val[0]? = some sb := by rw [hsbv]; simp [List.getElem?_eq_getElem hsbl]
    simp only [Slice.len, alloc.vec.Vec.len] at h
    by_cases hl1 : args.val.length = sb.params.val.length
    swap
    · rw [if_pos (by simp; scalar_tac)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_neg (by simp; scalar_tac)] at h
    have e256 : (BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS).val = 256 := by
      simp [BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS]
    by_cases hl2 : args.val.length ≤ 256
    swap
    · rw [if_pos (by have := e256; scalar_tac)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_neg (by have := e256; scalar_tac)] at h
    obtain ⟨typed, htyped, h⟩ := bind_ok_iff.mp h
    cases typed
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_pos rfl] at h
    have htyp := (tail_typed_loop2 (x := x) (cf := lf.ssa) 0#usize true htyped).2
    obtain ⟨i8, hi8, h⟩ := bind_ok_iff.mp h
    have hi8' := op_at_ok (arch := arch) hi8
    try simp only [lift, bind_ok] at h
    obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
    have hk : (UScalar.cast .Usize i8 : Usize).val = (absFx x arch).opAtR i.val := by
      rw [u32_usize]; exact hi8'
    have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
      rw [← hk]; simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := exit_ops_ok (arch := arch) ho
    cases o with
    | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    | some kt =>
    simp only at h
    obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
    have ho1' := op_ok ho1
    obtain ⟨jok, hjok, h⟩ := bind_ok_iff.mp h
    obtain ⟨aok, haok, h⟩ := bind_ok_iff.mp h
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    have hb3' := moves_ok_ok ar hb3
    cases b3
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_pos rfl] at h
    cases jok
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    rw [if_pos rfl] at h
    cases aok
    · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
    have hargs := (tail_args_loop3 (arch := arch) ar asc 0#usize true haok)
    have hjump : isTailJmpFunc (absFx x arch) kt.val callee.val = true := by
      unfold isTailJmpFunc
      rw [absFx_ops, ← ho1']
      cases o1 with
      | none => simp at hjok
      | some mo =>
        cases mo <;> simp at hjok ⊢
        exact hjok
    have hex : (absFx x arch).exitOps (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) =
        some kt.val := by rw [← hmv, ← ho']; rfl
    have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
        (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) = true := by
      rw [← hk]
      have e : movesEnd x.mf.ops.val (UScalar.cast .Usize i8 : Usize).val = mend.val := by
        rw [hk, hmv]
      rw [e]; exact hb3'.symm
    have hall1 : (List.range args.val.length).all (tailDirectTyped x.f lf.ssa args.val sb.params.val)
        = true := by
      simp only [List.all_eq_true, List.mem_range]; intro j hj; exact htyp j (Nat.zero_le _) hj
    have hall2 : (List.range args.val.length).all (tailDirectArg (absFx x arch) i.val
        ((absFx x arch).opAtR i.val) (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) args.val)
        = true := by
      simp only [List.all_eq_true, List.mem_range]; intro j hj
      have := hargs.2 j (Nat.zero_le _) hj
      rw [hk, hmv] at this; exact this

    have hce' : ¬ callee.val = x.f.id.val := fun c => hce (UScalar.eq_of_val_eq c)
    simp only [tailDirectRow, hfns, e0, absFx_ops, hex, hjump, hmo, hall1, hall2, hboxed, absFx_arch,
      hid, hl1, hl2, hce', decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.false_and,
      Bool.not_false, absFx_f]
    rw [← hl1]
    simp only [hall1, hall2, decide_eq_true hl2, Bool.and_true, Bool.true_and]

/-! ## `roots_in_frame` -/

theorem i16_cast_u64 (r : I16) (h : 0 ≤ r.val) :
    (IScalar.hcast .U64 (IScalar.cast .I64 r)).val = r.val.toNat := by
  rw [IScalar.hcast_val_eq, IScalar.cast_val_eq]
  have hr : r.val < 32768 := by scalar_tac
  have hb : r.val.bmod (2 ^ min IScalarTy.I64.numBits IScalarTy.I16.numBits) = r.val := by
    rw [show min IScalarTy.I64.numBits IScalarTy.I16.numBits = 16 from rfl]
    apply Int.bmod_eq_of_le_mul_two <;> first | omega | (norm_num <;> omega)
  rw [hb, show ((2 : Int) ^ UScalarTy.U64.numBits) = 18446744073709551616 from rfl,
    Int.emod_eq_of_lt h (by omega)]

theorem gc_kind_eq_ok {a b : beamc_core.abi.GcLocKind} {r : Bool}
    (h : BeamcCore.MachVerify.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind.eq a b = .ok r) :
    r = decide (a = b) := by
  cases a <;> cases b <;>
    simp_all [BeamcCore.MachVerify.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind.eq,
      read_discriminant, beamc_core.abi.GcLocKind.read_discriminant]

/-- The fact `roots_in_frame` checks of one StackMap root. -/
def RootInFrame (frame save : Nat) (r : beamc_core.abi.StackMapRoot) : Prop :=
  match rootRaw r with
  | some (.slot off) => off + 8 + save ≤ frame
  | _ => True

theorem roots_inner_loop {frame save : U64} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot} :
    ∀ j ok1, mach_verify.cert.roots_in_frame_loop0_loop0 frame save ok1 rs j = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < rs.val.length) →
        RootInFrame frame.val save.val rs.val[q] := by
  have H := loop_all_of rs.val.length
    (fun q => ∀ hq : q < rs.val.length, RootInFrame frame.val save.val rs.val[q])
    (fun j ok1 => mach_verify.cert.roots_in_frame_loop0_loop0 frame save ok1 rs j)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.roots_in_frame_loop0_loop0 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.roots_in_frame_loop0_loop0 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨smr, hsmr, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hsv⟩ := vec_index_ok hsmr
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      have hb' := gc_kind_eq_ok hb
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      subst ht
      cases b
      · simp at ho2; subst ho2
        refine ⟨rfl, fun hq => ?_⟩
        rw [← hsv]
        unfold RootInFrame rootRaw
        have hk : smr.loc_kind ≠ .StackSlot := by simpa using hb'
        split <;> try trivial
        rename_i off hr
        split at hr
        · split at hr <;> simp_all
        · simp at hr
      · simp only [↓reduceIte] at ho2
        have hk : smr.loc_kind = .StackSlot := by simpa using hb'
        simp only [lift, bind_ok] at ho2
        split at ho2
        · simp at ho2
        rename_i hneg
        obtain ⟨i4, hi4, ho2⟩ := bind_ok_iff.mp ho2
        obtain ⟨i5, hi5, ho2⟩ := bind_ok_iff.mp ho2
        split at ho2
        · simp at ho2
        rename_i hle
        simp at ho2; subst ho2
        refine ⟨rfl, fun hq => ?_⟩
        rw [← hsv]
        unfold RootInFrame rootRaw
        have hnn : 0 ≤ smr.reg_or_slot.val := by
          have := hneg; simp [IScalar.lt_equiv] at this; scalar_tac
        rw [if_pos hnn, hk]
        simp only
        have e4 := UScalar.add_equiv (IScalar.hcast .U64 (IScalar.cast .I64 smr.reg_or_slot)) 8#u64
        rw [hi4] at e4
        have e5 := UScalar.add_equiv i4 save
        rw [hi5] at e5
        have hv := i16_cast_u64 smr.reg_or_slot hnn
        simp at e4 e5 hle
        scalar_tac)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

theorem roots_outer_loop :
    ∀ s ok1, mach_verify.cert.roots_in_frame_loop0 x s ok1 = .ok true →
      ok1 = true ∧ ∀ q, s.val ≤ q → (hq : q < x.mf.safepoints.val.length) →
        ∀ r ∈ x.mf.safepoints.val[q].roots.val, RootInFrame x.frame.val x.save.val r := by
  have H := loop_all_of x.mf.safepoints.val.length
    (fun q => ∀ hq : q < x.mf.safepoints.val.length,
      ∀ r ∈ x.mf.safepoints.val[q].roots.val, RootInFrame x.frame.val x.save.val r)
    (fun s ok1 => mach_verify.cert.roots_in_frame_loop0 x s ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.roots_in_frame_loop0 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.roots_in_frame_loop0 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨ms, hms, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hmv⟩ := vec_index_ok hms
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      subst ht
      obtain ⟨hok, hall⟩ := roots_inner_loop 0#usize ok1 ho2
      refine ⟨hok, fun hq r hr => ?_⟩
      rw [← hmv] at hr
      obtain ⟨q, hq', rfl⟩ := List.getElem_of_mem hr
      exact hall q (Nat.zero_le _) hq')
  intro s ok1 h
  obtain ⟨h1, h2⟩ := H s ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

theorem roots_in_frame_ok (h : mach_verify.cert.roots_in_frame x = .ok true) :
    rootsInFrameB (absFx x arch) = true := by
  unfold mach_verify.cert.roots_in_frame at h
  obtain ⟨-, hall⟩ := roots_outer_loop 0#usize true h
  simp only [rootsInFrameB, absFx, List.all_map, List.all_eq_true, Function.comp_apply]
  intro sp hsp fl hfl
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hsp
  simp only [List.mem_filterMap] at hfl
  obtain ⟨r, hr, hra⟩ := hfl
  have := hall q (Nat.zero_le _) hq r hr
  unfold RootInFrame at this
  cases fl with
  | slot off =>
    rw [(rootAbs_slot_iff _ _ _).mp hra] at this
    exact decide_eq_true this
  | reg _ => rfl

/-! ## `tail_mfa_row` -/

theorem keys_cmp_loop {a b : Slice U8} {n : Usize} (ha : n.val ≤ a.val.length)
    (hb : n.val ≤ b.val.length) :
    ∀ k (i : Usize) (res r : I32), n.val - i.val = k →
      beamc_core.beam.keys.cmp_bytes_loop a b n i res = .ok r →
      (r = 0#i32 ↔ res = 0#i32 ∧ ∀ j, i.val ≤ j → j < n.val → a.val[j]? = b.val[j]?) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i res r hk h
  unfold beamc_core.beam.keys.cmp_bytes_loop at h
  by_cases hin : i < n
  · rw [if_pos hin] at h
    have hin' : i.val < n.val := hin
    by_cases hr : res = 0#i32
    · rw [if_pos hr] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_iff.mp h
      obtain ⟨x2, hx2, h⟩ := bind_ok_iff.mp h
      obtain ⟨r1, hr1, h⟩ := bind_ok_iff.mp h
      obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
      have hi3' := add_one_ok hi3
      obtain ⟨hia, ex1⟩ := slice_index_ok' hx1
      obtain ⟨hib, ex2⟩ := slice_index_ok' hx2
      rw [ih _ (by omega) i3 r1 r rfl h]
      subst hr
      have ga : a.val[i.val]? = some x1 := by rw [ex1]; exact List.getElem?_eq_getElem hia
      have gb : b.val[i.val]? = some x2 := by rw [ex2]; exact List.getElem?_eq_getElem hib
      by_cases c1 : x1 < x2
      · rw [if_pos c1] at hr1
        have : r1 = (-1)#i32 := by simpa using hr1.symm
        subst this
        have hne : a.val[i.val]? ≠ b.val[i.val]? := by
          rw [ga, gb]; intro e; simp only [Option.some.injEq] at e; subst e
          exact absurd c1 (by scalar_tac)
        constructor
        · rintro ⟨c, -⟩; exact absurd c (by decide)
        · rintro ⟨-, hall⟩; exact absurd (hall i.val le_rfl hin') hne
      · rw [if_neg c1] at hr1
        by_cases c2 : x1 > x2
        · rw [if_pos c2] at hr1
          have : r1 = 1#i32 := by simpa using hr1.symm
          subst this
          have hne : a.val[i.val]? ≠ b.val[i.val]? := by
            rw [ga, gb]; intro e; simp only [Option.some.injEq] at e; subst e
            exact absurd c2 (by scalar_tac)
          constructor
          · rintro ⟨c, -⟩; exact absurd c (by decide)
          · rintro ⟨-, hall⟩; exact absurd (hall i.val le_rfl hin') hne
        · rw [if_neg c2] at hr1
          have : r1 = 0#i32 := by simpa using hr1.symm
          subst this
          have heq : x1 = x2 := by
            apply UScalar.eq_of_val_eq
            have c1' : ¬ x1.val < x2.val := c1
            have c2' : ¬ x2.val < x1.val := c2
            omega
          constructor
          · rintro ⟨-, hall⟩
            refine ⟨rfl, fun j hj hjn => ?_⟩
            rcases Nat.eq_or_lt_of_le hj with e | e
            · subst e; rw [ga, gb, heq]
            · exact hall j (by omega) hjn
          · rintro ⟨-, hall⟩
            exact ⟨rfl, fun j hj hjn => hall j (by omega) hjn⟩
    · rw [if_neg hr] at h
      have : r = res := by simpa using h.symm
      subst this
      simp [hr]
  · rw [if_neg hin] at h
    have : r = res := by simpa using h.symm
    subst this
    have hin' : ¬ i.val < n.val := hin
    constructor
    · intro e; exact ⟨e, fun j hj hjn => absurd (by omega : i.val < n.val) hin'⟩
    · exact fun ⟨e, _⟩ => e

theorem keys_cmp_zero {a b : Slice U8} {r : I32}
    (h : BeamcCore.MachVerify.beam.keys.cmp_bytes a b = .ok r) : r = 0#i32 ↔ a.val = b.val := by
  change beamc_core.beam.keys.cmp_bytes a b = _ at h
  unfold beamc_core.beam.keys.cmp_bytes at h
  obtain ⟨n, hn, h⟩ := bind_ok_iff.mp h
  have nv : n.val = min a.val.length b.val.length := by
    split at hn
    · rename_i c
      have c' : a.val.length < b.val.length := by simpa [Slice.len_val] using c
      rw [← Result.ok_injective hn, Slice.len_val]; simp [Slice.length]; omega
    · rename_i c
      have c' : ¬ a.val.length < b.val.length := by simpa [Slice.len_val] using c
      rw [← Result.ok_injective hn, Slice.len_val]; simp [Slice.length]; omega
  obtain ⟨res, hres, h⟩ := bind_ok_iff.mp h
  have L := keys_cmp_loop (a := a) (b := b) (n := n) (by omega) (by omega) _ 0#usize 0#i32 res
    rfl hres
  have hlen : a.val = b.val → ∀ j, j < n.val → a.val[j]? = b.val[j]? := by
    intro e j _; rw [e]
  by_cases hr0 : res = 0#i32
  · have hall := (L.mp hr0).2
    have hc : (res != 0#i32) = false := by simp [hr0]
    rw [hc] at h
    simp only [Bool.false_eq_true, if_false] at h
    split at h
    · rename_i c
      have c' : a.val.length < b.val.length := by simpa [Slice.len_val] using c
      have : r = (-1)#i32 := by simpa using h.symm
      subst this
      constructor
      · intro c; exact absurd c (by decide)
      · intro e; rw [e] at c'; omega
    · split at h
      · rename_i c1 c
        have c' : a.val.length > b.val.length := by simpa [Slice.len_val] using c
        have : r = 1#i32 := by simpa using h.symm
        subst this
        constructor
        · intro c; exact absurd c (by decide)
        · intro e; rw [e] at c'; omega
      · rename_i c1 c2
        have c1' : ¬ a.val.length < b.val.length := by simpa [Slice.len_val] using c1
        have c2' : ¬ a.val.length > b.val.length := by simpa [Slice.len_val] using c2
        have : r = 0#i32 := by simpa using h.symm
        subst this
        simp only [true_iff]
        apply List.ext_getElem?
        intro j
        by_cases hj : j < a.val.length
        · exact hall j (by simp) (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have hc : (res != 0#i32) = true := by simpa using hr0
    rw [if_pos hc] at h
    have : r = res := by simpa using h.symm
    subst this
    constructor
    · intro c; exact absurd c hr0
    · intro e; exact L.mpr ⟨rfl, fun j _ hj => hlen e j hj⟩

theorem deref_val {s : String} {t : Str}
    (h : BeamcCore.MachVerify.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = .ok t) :
    t.val = beamc_core.utf8Bytes s := by
  change _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = _ at h
  unfold _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at h
  split at h
  · have e := Result.ok_injective h
    subst e
    simp [Slice.from_val]
  · simp at h

theorem str_cmp_iff {s : String} {s1 t : Str} {lit : String} {r : I32}
    (hs : s1.val = beamc_core.utf8Bytes s) (hl : t.val = beamc_core.utf8Bytes lit)
    (h : BeamcCore.MachVerify.beam.keys.cmp_bytes s1 t = .ok r) :
    r = 0#i32 ↔ s = lit := by
  rw [keys_cmp_zero h, hs, hl]
  exact ⟨BeamcProofs.Lift.AtomTable.utf8Bytes_inj, fun e => e ▸ rfl⟩

/-- A row of the extracted `ADMITTED` table names the entry `t` of `f0Builtins` and matches
`f0SyncOnly` on `fetch_local`. -/
def AdmittedRow (e : mach_verify.linear.table.Admitted) (t : String × String × Nat) : Prop :=
  e.module.val = beamc_core.utf8Bytes t.1 ∧ e.function.val = beamc_core.utf8Bytes t.2.1 ∧
    e.arity.val = t.2.2 ∧ e.fetch_local = decide (t ∉ f0SyncOnly)

/-- **The extracted `ADMITTED` is `f0Builtins`, row for row** (A0: one list; adding a builtin is
adding a row on both sides, `f0_builtins_match_the_lean_spec` keeps them equal). -/
private theorem f0Builtins_length : f0Builtins.length = 240 := by decide +kernel

private theorem admitted_count_val :
    mach_verify.linear.table.ADMITTED_COUNT.val = f0Builtins.length := by
  rw [mach_verify.linear.table.ADMITTED_COUNT, f0Builtins_length]
  rfl

private def checkAdmitted :
    List mach_verify.linear.table.Admitted → List (String × String × Nat) → Bool
  | [], [] => true
  | e :: es, t :: ts =>
    decide (e.module.val = beamc_core.utf8Bytes t.1) &&
    decide (e.function.val = beamc_core.utf8Bytes t.2.1) &&
    decide (e.arity.val = t.2.2) &&
    decide (e.fetch_local = decide (t ∉ f0SyncOnly)) &&
    checkAdmitted es ts
  | _, _ => false

private theorem checkAdmitted_forall2 :
    ∀ {es ts}, checkAdmitted es ts = true → List.Forall₂ AdmittedRow es ts
  | [], [], _ => .nil
  | e :: es, t :: ts, h => by
    simp only [checkAdmitted, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩ (checkAdmitted_forall2 h.2)
  | [], _ :: _, h => by simp [checkAdmitted] at h
  | _ :: _, [], h => by simp [checkAdmitted] at h

private theorem admitted_forall2 :
    List.Forall₂ AdmittedRow mach_verify.linear.table.ADMITTED.val f0Builtins :=
  checkAdmitted_forall2 (by rw [mach_verify.linear.table.ADMITTED]; decide +kernel)

private theorem forall₂_getElem? {α β} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : Nat) (hk : k < l₂.length) :
    ∃ a b, l₁[k]? = some a ∧ l₂[k]? = some b ∧ R a b := by
  induction h generalizing k with
  | nil => simp at hk
  | cons hab htl ih =>
    cases k with
    | zero => exact ⟨_, _, rfl, rfl, hab⟩
    | succ k' => exact ih k' (by simpa using hk)

theorem admitted_index {i : Usize} (hi : i.val < f0Builtins.length) :
    ∃ e, Array.index_usize mach_verify.linear.table.ADMITTED i = .ok e ∧
      ∃ t, f0Builtins[i.val]? = some t ∧ AdmittedRow e t := by
  obtain ⟨e, t, he, ht, hrow⟩ := forall₂_getElem? admitted_forall2 i.val hi
  refine ⟨e, ?_, t, ht, hrow⟩
  simp [Array.index_usize, Array.getElem?_Usize_eq, he]

/-- One row: `admitted_row` decides whether row `t` is `sm:sf/n`. -/
theorem admitted_row_ok {e : mach_verify.linear.table.Admitted} {t : String × String × Nat}
    {sm sf : String} {s1 s3 : Str} {n : Usize} {b : Bool} (row : AdmittedRow e t)
    (v1 : s1.val = beamc_core.utf8Bytes sm) (v3 : s3.val = beamc_core.utf8Bytes sf)
    (h : mach_verify.linear.table.admitted_row e s1 s3 n = .ok b) :
    b = decide (t = (sm, sf, n.val)) := by
  obtain ⟨rm, rf, ra, _⟩ := row
  unfold mach_verify.linear.table.admitted_row at h
  simp only [BeamcCore.MachVerify.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at h
  by_cases ha : e.arity = n
  · rw [if_pos ha] at h
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain ⟨a2, ha2, h⟩ := bind_ok_iff.mp h
    obtain ⟨c1, hc1, h⟩ := bind_ok_iff.mp h
    obtain rfl := Result.ok_injective ha1
    obtain rfl := Result.ok_injective ha2
    try (rw [hc1] at h
         obtain ⟨c1', hc1', h⟩ := bind_ok_iff.mp h
         have ec := Result.ok_injective hc1'
         subst ec)
    have e1 := str_cmp_iff rm v1 hc1
    by_cases hsm : t.1 = sm
    · rw [if_pos (e1.mpr hsm)] at h
      obtain ⟨a3, ha3, h⟩ := bind_ok_iff.mp h
      obtain ⟨a4, ha4, h⟩ := bind_ok_iff.mp h
      obtain rfl := Result.ok_injective ha3
      obtain rfl := Result.ok_injective ha4
      obtain ⟨c2, hc2, h⟩ := bind_ok_iff.mp h
      try (rw [hc2] at h
           obtain ⟨c2', hc2', h⟩ := bind_ok_iff.mp h
           have ec := Result.ok_injective hc2'
           subst ec)
      have e2 := str_cmp_iff rf v3 hc2
      have hb : b = decide (c2 = 0#i32) := by simpa using h.symm
      subst hb
      have hav : t.2.2 = n.val := by rw [← ra, ha]
      obtain ⟨t1, t2, t3⟩ := t
      simp only at hsm e2 hav
      subst hsm hav
      by_cases hsf : t2 = sf
      · simp [hsf, e2.mpr hsf]
      · have hc : ¬ (c2 = 0#i32) := fun c => hsf (e2.mp c)
        rw [decide_eq_false hc]
        simp [hsf]
    · rw [if_neg (fun c => hsm (e1.mp c))] at h
      have : b = false := by simpa using h.symm
      subst this
      obtain ⟨t1, t2, t3⟩ := t
      simp only at hsm
      simp [hsm]
  · rw [if_neg ha] at h
    have : b = false := by simpa using h.symm
    subst this
    have hn : t.2.2 ≠ n.val := fun c => ha (UScalar.eq_of_val_eq (by rw [ra, c]))
    obtain ⟨t1, t2, t3⟩ := t
    simp only at hn
    simp [hn]

/-- The scan from row `i` on: `true` iff some `fetch_local: true` row at or after `i` is `sm:sf/n`. -/
theorem f0_builtin_loop_ok {sm sf : String} {s1 s3 : Str} {n : Usize}
    (v1 : s1.val = beamc_core.utf8Bytes sm) (v3 : s3.val = beamc_core.utf8Bytes sf) :
    ∀ k (i : Usize) (b : Bool), f0Builtins.length - i.val = k →
      mach_verify.linear.table.f0_builtin_fetch_local_loop s1 s3 n i = .ok b →
      b = decide (∃ j t, i.val ≤ j ∧ f0Builtins[j]? = some t ∧ t = (sm, sf, n.val) ∧ t ∉ f0SyncOnly) := by
  intro k
  induction k with
  | zero =>
    intro i b hk h
    unfold mach_verify.linear.table.f0_builtin_fetch_local_loop at h
    have hc : mach_verify.linear.table.ADMITTED_COUNT.val = f0Builtins.length :=
      admitted_count_val
    rw [if_pos (by
      have : f0Builtins.length ≤ i.val := by omega
      show mach_verify.linear.table.ADMITTED_COUNT ≤ i
      rw [UScalar.le_equiv, hc]; exact this)] at h
    have : b = false := by simpa using h.symm
    subst this
    symm
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j t hij hj _
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  | succ k ih =>
    intro i b hk h
    have hi : i.val < f0Builtins.length := by omega
    unfold mach_verify.linear.table.f0_builtin_fetch_local_loop at h
    have hc : mach_verify.linear.table.ADMITTED_COUNT.val = f0Builtins.length :=
      admitted_count_val
    rw [if_neg (by
      show ¬ mach_verify.linear.table.ADMITTED_COUNT ≤ i
      rw [UScalar.le_equiv, hc]; omega)] at h
    obtain ⟨b0, hb0, h⟩ := bind_ok_iff.mp h
    unfold mach_verify.linear.table.admitted_fetch_local_at at hb0
    obtain ⟨e, he, hb0⟩ := bind_ok_iff.mp hb0
    obtain ⟨e', he', t, ht, row⟩ := admitted_index hi
    rw [he'] at he
    have heq : e' = e := Result.ok_injective he
    subst e'
    have hfl : e.fetch_local = decide (t ∉ f0SyncOnly) := row.2.2.2
    have hrow0 : b0 = decide (t = (sm, sf, n.val) ∧ t ∉ f0SyncOnly) := by
      by_cases hf : e.fetch_local = true
      · rw [if_pos hf] at hb0
        have hr := admitted_row_ok row v1 v3 hb0
        have hns : t ∉ f0SyncOnly := of_decide_eq_true (hfl.symm.trans hf)
        rw [hr]; simp [hns]
      · rw [if_neg hf] at hb0
        have : b0 = false := by simpa using hb0.symm
        have hflf : e.fetch_local = false := Bool.eq_false_iff.mpr hf
        have hns : t ∈ f0SyncOnly := by
          have : decide (t ∉ f0SyncOnly) = false := hfl.symm.trans hflf
          exact of_not_not (decide_eq_false_iff_not.mp this)
        simp [this, hns]
    by_cases hit : b0 = true
    · rw [if_pos hit] at h
      have : b = true := by simpa using h.symm
      subst this
      rw [hit] at hrow0
      obtain ⟨heq, hns⟩ := of_decide_eq_true hrow0.symm
      symm
      simp only [decide_eq_true_eq]
      exact ⟨i.val, t, le_refl _, ht, heq, hns⟩
    · rw [if_neg hit] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
      have hv : i1.val = i.val + 1 := add_one_ok hi1
      have rest := ih i1 b (by omega) h
      rw [rest]
      have hnot : ¬ (t = (sm, sf, n.val) ∧ t ∉ f0SyncOnly) := fun c =>
        hit (hrow0.trans (decide_eq_true c))
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j, t', hj, hjt, rfl, hns⟩
        exact ⟨j, _, by omega, hjt, rfl, hns⟩
      · rintro ⟨j, t', hj, hjt, rfl, hns⟩
        refine ⟨j, _, ?_, hjt, rfl, hns⟩
        rcases Nat.eq_or_lt_of_le hj with e | e
        · subst e
          rw [ht] at hjt
          have hteq : t = (sm, sf, n.val) := Option.some.inj hjt
          exact absurd ⟨hteq, hteq ▸ hns⟩ hnot
        · omega

theorem f0_builtin_ok {atoms : List String} {mi fi : Nat} {sm sf : String} {s1 s3 : Str}
    {n : Usize} {b : Bool}
    (hm : atoms[mi]? = some sm) (hf : atoms[fi]? = some sf)
    (hs1 : BeamcCore.MachVerify.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = .ok s1)
    (hs3 : BeamcCore.MachVerify.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = .ok s3)
    (h : mach_verify.linear.table.f0_builtin_fetch_local s1 s3 n = .ok b) :
    b = isF0Commutes atoms mi fi n.val := by
  have r := f0_builtin_loop_ok (deref_val hs1) (deref_val hs3) _ 0#usize b rfl h
  unfold isF0Commutes
  rw [hm, hf, r]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, t, -, hj, rfl, hns⟩
    exact ⟨List.mem_of_getElem? hj, hns⟩
  · rintro ⟨mem, hns⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨j, _, Nat.zero_le _, hj, rfl, hns⟩

/-- The extracted checker admits `erlang:display/1` (the certified hello world's only call): read
through an atom table naming `erlang` and `display`, `f0_builtin_fetch_local` answers `true`. -/
theorem f0_builtin_display {atoms : List String} {mi fi : Nat} {s1 s3 : Str} {n : Usize} {b : Bool}
    (hm : atoms[mi]? = some "erlang") (hf : atoms[fi]? = some "display")
    (hs1 : BeamcCore.MachVerify.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "erlang" = .ok s1)
    (hs3 : BeamcCore.MachVerify.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "display" = .ok s3)
    (hn : n.val = 1) (h : mach_verify.linear.table.f0_builtin_fetch_local s1 s3 n = .ok b) : b = true := by
  rw [f0_builtin_ok hm hf hs1 hs3 h]
  unfold isF0Commutes
  rw [hm, hf, hn]
  decide

/-- An extracted argument pattern is the spec pattern `q`. -/
def ArgPatRow : mach_verify.linear.table.ArgPat → F0ArgPat → Prop
  | .Any, .any => True
  | .Nil, .nil => True
  | .Atom s, .atom a => s.val = beamc_core.utf8Bytes a
  | .SelfPid, .selfPid => True
  | .Pair s, .pair a => s.val = beamc_core.utf8Bytes a
  | _, _ => False

/-- A row of the extracted `ARG_ADMITTED` table is the entry `t` of `f0ArgBuiltins`: the same
name and arity, one spec pattern per argument, and the extracted pattern of every argument
position is that pattern (positions from `arity` on are padding, unused by the gate). -/
def ArgRow (e : mach_verify.linear.table.ArgAdmitted)
    (t : String × String × Nat × List F0ArgPat) : Prop :=
  e.module.val = beamc_core.utf8Bytes t.1 ∧ e.function.val = beamc_core.utf8Bytes t.2.1 ∧
    e.arity.val = t.2.2.1 ∧ t.2.2.2.length = t.2.2.1 ∧
    ∀ k, k < t.2.2.1 → ∃ p q, e.pats.val[k]? = some p ∧ t.2.2.2[k]? = some q ∧ ArgPatRow p q

/-- **The extracted `ARG_ADMITTED` is `f0ArgBuiltins`, row for row** (one list; adding an
argument row is adding it on both sides). -/
theorem arg_admitted_index {i : Usize} (hi : i.val < f0ArgBuiltins.length) :
    ∃ e, Array.index_usize mach_verify.linear.table.ARG_ADMITTED i = .ok e ∧
      ∃ t, f0ArgBuiltins[i.val]? = some t ∧ ArgRow e t := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, mach_verify.linear.table.ARG_ADMITTED,
    Array.make_val]
  generalize i.val = j at hi ⊢
  simp only [f0ArgBuiltins, List.length_cons, List.length_nil] at hi
  interval_cases j <;>
    refine ⟨_, rfl, _, rfl, ?_, ?_, rfl, rfl, ?_⟩ <;>
    first
      | rfl
      | decide +kernel
      | (intro k hk
         simp only at hk
         interval_cases k <;>
           exact ⟨_, _, rfl, rfl, by simp only [ArgPatRow] <;> first | trivial | rfl | decide +kernel⟩)

/-- One row: `arg_admitted_at` decides whether row `i` (the entry `t`) is named `sm:sf/n`. -/
theorem arg_admitted_at_ok {i : Usize} {t : String × String × Nat × List F0ArgPat}
    {e : mach_verify.linear.table.ArgAdmitted}
    {sm sf : String} {s1 s3 : Str} {n : Usize} {b : Bool}
    (he : Array.index_usize mach_verify.linear.table.ARG_ADMITTED i = .ok e) (row : ArgRow e t)
    (v1 : s1.val = beamc_core.utf8Bytes sm) (v3 : s3.val = beamc_core.utf8Bytes sf)
    (h : mach_verify.linear.table.arg_admitted_at i s1 s3 n = .ok b) :
    b = decide (argRowName t = (sm, sf, n.val)) := by
  obtain ⟨rm, rf, ra, -, -⟩ := row
  unfold mach_verify.linear.table.arg_admitted_at at h
  obtain ⟨e', he', h⟩ := bind_ok_iff.mp h
  rw [he] at he'
  obtain rfl := Result.ok_injective he'
  simp only [BeamcCore.MachVerify.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at h
  by_cases ha : e.arity = n
  · rw [if_pos ha] at h
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain ⟨a2, ha2, h⟩ := bind_ok_iff.mp h
    obtain ⟨c1, hc1, h⟩ := bind_ok_iff.mp h
    obtain rfl := Result.ok_injective ha1
    obtain rfl := Result.ok_injective ha2
    try (rw [hc1] at h
         obtain ⟨c1', hc1', h⟩ := bind_ok_iff.mp h
         have ec := Result.ok_injective hc1'
         subst ec)
    have e1 := str_cmp_iff rm v1 hc1
    by_cases hsm : t.1 = sm
    · rw [if_pos (e1.mpr hsm)] at h
      obtain ⟨a3, ha3, h⟩ := bind_ok_iff.mp h
      obtain ⟨a4, ha4, h⟩ := bind_ok_iff.mp h
      obtain rfl := Result.ok_injective ha3
      obtain rfl := Result.ok_injective ha4
      obtain ⟨c2, hc2, h⟩ := bind_ok_iff.mp h
      try (rw [hc2] at h
           obtain ⟨c2', hc2', h⟩ := bind_ok_iff.mp h
           have ec := Result.ok_injective hc2'
           subst ec)
      have e2 := str_cmp_iff rf v3 hc2
      have hb : b = decide (c2 = 0#i32) := by simpa using h.symm
      subst hb
      have hav : t.2.2.1 = n.val := by rw [← ra, ha]
      obtain ⟨t1, t2, t3, t4⟩ := t
      simp only [argRowName] at hsm e2 hav ⊢
      subst hsm hav
      by_cases hsf : t2 = sf
      · simp [hsf, e2.mpr hsf]
      · have hc : ¬ (c2 = 0#i32) := fun c => hsf (e2.mp c)
        rw [decide_eq_false hc]
        simp [hsf]
    · rw [if_neg (fun c => hsm (e1.mp c))] at h
      have : b = false := by simpa using h.symm
      subst this
      obtain ⟨t1, t2, t3, t4⟩ := t
      simp only [argRowName] at hsm ⊢
      simp [hsm]
  · rw [if_neg ha] at h
    have : b = false := by simpa using h.symm
    subst this
    have hn : t.2.2.1 ≠ n.val := fun c => ha (UScalar.eq_of_val_eq (by rw [ra, c]))
    obtain ⟨t1, t2, t3, t4⟩ := t
    simp only [argRowName] at hn ⊢
    simp [hn]

/-- The scan from row `i` on finds the first row at or after `i` named `sm:sf/n`. -/
theorem arg_row_from_loop_ok {sm sf : String} {s1 s3 : Str} {n : Usize}
    (v1 : s1.val = beamc_core.utf8Bytes sm) (v3 : s3.val = beamc_core.utf8Bytes sf) :
    ∀ k (i : Usize) (r : Option Usize), f0ArgBuiltins.length - i.val = k →
      mach_verify.linear.table.arg_row_from_loop s1 s3 n i = .ok r →
      r.map (·.val) = argRowFrom sm sf n.val i.val (f0ArgBuiltins.drop i.val) := by
  have hc : mach_verify.linear.table.ARG_ADMITTED_COUNT.val = f0ArgBuiltins.length := by
    simp [mach_verify.linear.table.ARG_ADMITTED_COUNT, f0ArgBuiltins]
  intro k
  induction k with
  | zero =>
    intro i r hk h
    unfold mach_verify.linear.table.arg_row_from_loop at h
    have hle : f0ArgBuiltins.length ≤ i.val := by omega
    rw [if_pos (by
      show mach_verify.linear.table.ARG_ADMITTED_COUNT ≤ i
      rw [UScalar.le_equiv, hc]; exact hle)] at h
    have : r = none := by simpa using h.symm
    subst this
    rw [List.drop_eq_nil_of_le hle]
    rfl
  | succ k ih =>
    intro i r hk h
    have hi : i.val < f0ArgBuiltins.length := by omega
    unfold mach_verify.linear.table.arg_row_from_loop at h
    rw [if_neg (by
      show ¬ mach_verify.linear.table.ARG_ADMITTED_COUNT ≤ i
      rw [UScalar.le_equiv, hc]; omega)] at h
    obtain ⟨b0, hb0, h⟩ := bind_ok_iff.mp h
    obtain ⟨e, he, t, ht, row⟩ := arg_admitted_index hi
    have hrow := arg_admitted_at_ok he row v1 v3 hb0
    have hdrop : f0ArgBuiltins.drop i.val = t :: f0ArgBuiltins.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      congr
      exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans ht)
    rw [hdrop]
    simp only [argRowFrom]
    by_cases hit : b0 = true
    · rw [if_pos hit] at h
      have : r = some i := by simpa using h.symm
      subst this
      rw [hit] at hrow
      rw [if_pos (of_decide_eq_true hrow.symm)]
      rfl
    · rw [if_neg hit] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
      have hv : i1.val = i.val + 1 := add_one_ok hi1
      have hnot : ¬ argRowName t = (sm, sf, n.val) := by
        intro c; apply hit; rw [hrow]; simp [c]
      rw [if_neg hnot]
      have rest := ih i1 r (by omega) h
      rw [rest, hv]

/-- **`arg_row_from` is `f0ArgRowFrom`**: the extracted gate's scan for `sm:sf/n` from row
`start` answers the index of the first row of `f0ArgBuiltins` at or after `start` named
`sm:sf/n`, or none. -/
theorem arg_row_from_ok {sm sf : String} {s1 s3 : Str} {n start : Usize} {r : Option Usize}
    (v1 : s1.val = beamc_core.utf8Bytes sm) (v3 : s3.val = beamc_core.utf8Bytes sf)
    (h : mach_verify.linear.table.arg_row_from s1 s3 n start = .ok r) :
    r.map (·.val) = f0ArgRowFrom sm sf n.val start.val :=
  arg_row_from_loop_ok v1 v3 _ start r rfl h

/-- No argument row is named like an `ADMITTED` row: name-level admission would admit every
argument, so a name is on one list or the other. -/
theorem arg_builtins_disjoint :
    ∀ t ∈ f0ArgBuiltins, argRowName t ∉ f0Builtins := by
  decide

theorem atom_word {a : U32} {t : U64} (h : BeamcCore.MachVerify.abi.encode_atom a = .ok t) :
    t.val = a.val * 64 + 11 := by
  change beamc_core.abi.encode_atom a = _ at h
  obtain ⟨t', e, -, hv, -⟩ := BeamcProofs.Abi.encode_atom_spec a
  rw [e] at h
  have := Result.ok_injective h
  subst this
  exact hv

theorem or_disjoint {x y : U64} {k : Nat} (hx : x.val < 2 ^ k) (hy : y.val % 2 ^ k = 0) :
    (x ||| y).val = x.val + y.val := by
  rw [UScalar.val_or]
  obtain ⟨q, hq⟩ : ∃ q, y.val = 2 ^ k * q := ⟨y.val / 2 ^ k, by
    have := Nat.div_add_mod y.val (2 ^ k); omega⟩
  rw [hq, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
  omega

theorem packed_mfa_ok {m f : U32} {n : Usize} {o : Option U64}
    (h : mach_verify.linear.matcher.packed_mfa m f n = .ok o) :
    o.map (·.val) = packedMfa m.val f.val n.val := by
  unfold mach_verify.linear.matcher.packed_mfa at h
  obtain ⟨m', hm, h⟩ := bind_ok_iff.mp h
  obtain ⟨f', hf, h⟩ := bind_ok_iff.mp h
  have vm := atom_word hm
  have vf := atom_word hf
  have hmask : ∀ t : U64, (t &&& BeamcCore.MachVerify.abi.TAG_IMMED2_MASK).val = t.val % 64 := by
    intro t
    unfold BeamcCore.MachVerify.abi.TAG_IMMED2_MASK
    rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have tagA : BeamcCore.MachVerify.abi.TAG_ATOM = 11#u64 := by
    unfold BeamcCore.MachVerify.abi.TAG_ATOM; rfl
  have k1 : (m' &&& BeamcCore.MachVerify.abi.TAG_IMMED2_MASK) = BeamcCore.MachVerify.abi.TAG_ATOM := by
    rw [tagA]; apply UScalar.eq_of_val_eq; rw [hmask, vm]; simp <;> omega
  have k2 : (f' &&& BeamcCore.MachVerify.abi.TAG_IMMED2_MASK) = BeamcCore.MachVerify.abi.TAG_ATOM := by
    rw [tagA]; apply UScalar.eq_of_val_eq; rw [hmask, vf]; simp <;> omega
  simp only [lift, bind_ok, k1, k2, bne_self_eq_false, Bool.false_eq_true, if_false] at h
  have sh6 : BeamcCore.MachVerify.abi.IMMED2_SHIFT = 6#u32 := by
    unfold BeamcCore.MachVerify.abi.IMMED2_SHIFT; rfl
  rw [sh6] at h
  obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
  obtain ⟨fid, hfid, h⟩ := bind_ok_iff.mp h
  rw [BeamcProofs.ushr_u_ok _ _ (by simp)] at hmid hfid
  have vmid : mid.val = m.val := by
    have := Result.ok_injective hmid
    subst this
    simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have e : m'.bv.toNat = m'.val := rfl
    rw [e, vm]; simp; omega
  have vfid : fid.val = f.val := by
    have := Result.ok_injective hfid
    subst this
    simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have e : f'.bv.toNat = f'.val := rfl
    rw [e, vf]; simp; omega
  have var : (UScalar.cast .U64 n : U64).val = n.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have h1 : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
    have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits :=
      Nat.pow_le_pow_right (by norm_num)
        (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
    omega
  generalize (UScalar.cast .U64 n : U64) = ar at h var
  unfold packedMfa
  by_cases c1 : mid > 65535#u64
  · rw [if_pos c1] at h
    have : o = none := by simpa using h.symm
    subst this
    have : ¬ m.val ≤ 0xFFFF := by have := c1; scalar_tac
    simp [this]
  rw [if_neg c1] at h
  by_cases c2 : fid > 65535#u64
  · rw [if_pos c2] at h
    have : o = none := by simpa using h.symm
    subst this
    have : ¬ f.val ≤ 0xFFFF := by have := c2; scalar_tac
    simp [this]
  rw [if_neg c2] at h
  by_cases c3 : ar > 65535#u64
  · rw [if_pos c3] at h
    have : o = none := by simpa using h.symm
    subst this
    have : ¬ n.val ≤ 0xFFFF := by have := c3; scalar_tac
    simp [this]
  rw [if_neg c3] at h
  have bm : m.val ≤ 0xFFFF := by have := c1; scalar_tac
  have bf : f.val ≤ 0xFFFF := by have := c2; scalar_tac
  have bn : n.val ≤ 0xFFFF := by have := c3; scalar_tac
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
  simp (disch := decide) only [BeamcProofs.ushl_lit] at hi2 hi4
  have v2 : i2.val = f.val * 65536 := by
    have := Result.ok_injective hi2
    subst this
    simp only [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have e : fid.bv.toNat = fid.val := rfl
    rw [e, vfid]; simp; omega
  have v4 : i4.val = n.val * 4294967296 := by
    have := Result.ok_injective hi4
    subst this
    simp only [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have e : ar.bv.toNat = ar.val := rfl
    rw [e, var]; simp; omega
  have hoo : o = some ((mid ||| i2) ||| i4) := by simpa using h.symm
  subst hoo
  have v3 : (mid ||| i2).val = m.val + f.val * 65536 :=
    by rw [or_disjoint (k := 16) (by rw [vmid]; omega) (by rw [v2]; omega), vmid, v2]
  have v5 : ((mid ||| i2) ||| i4).val = m.val + f.val * 65536 + n.val * 4294967296 :=
    by rw [or_disjoint (k := 32) (by rw [v3]; omega) (by rw [v4]; omega), v3, v4]
  simp [bm, bf, bn, v5]

theorem amp_func_id {v : U32}
    (h : BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.func_id
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyMfaPacked = .ok v) :
    v.val = applyMfaPackedId := by
  have c25 : ∀ p, (UScalar.cast .U32 (Usize.ofNatCore 25 p) : U32) = 25#u32 := fun p => by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [Usize.ofNatCore] <;> decide)]
    first | rfl | simp [Usize.ofNatCore]
  have s1 : (25#u32 - 1#u32 : Result U32) = .ok 24#u32 := rfl
  have s2 : (core.num.U32.MAX - 24#u32 : Result U32) = .ok 4294967271#u32 := by
    first | rfl | (unfold core.num.U32.MAX; rfl) | decide
  have dv : (IScalar.hcast .U32
      (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant
        .ApplyMfaPacked) : U32) = 21#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IScalar.hcast_val_eq]
    first
      | rfl
      | simp [BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]
      | (simp [BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]; rfl)
  have s3 : (4294967271#u32 + 21#u32 : Result U32) = .ok 4294967292#u32 := rfl
  have e : BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.func_id
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyMfaPacked = .ok 4294967292#u32 := by
    unfold BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.func_id
      BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID
      BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.ALL
    simp [lift, read_discriminant, Array.to_slice, Slice.len]
    simp only [c25, s1, bind_ok, s2, dv, s3]
  rw [e] at h
  have := Result.ok_injective h
  subst this
  rfl

theorem ctxw_off {j : Usize} {i18 i19 i20 off : U64}
    (h18 : (IScalar.hcast .U64 BeamcCore.MachVerify.abi.CTX_OFF_X_REGS : U64) = i18)
    (h19 : (UScalar.cast .U64 j : U64) = i19) (h20 : 8#u64 * i19 = Result.ok i20)
    (hoff : i18 + i20 = Result.ok off) (hj : j.val < 16) :
    off.bv = BitVec.ofNat 64 (0x68 + 8 * j.val) := by
  have e18 : i18.val = 104 := by
    rw [← h18, IScalar.hcast_val_eq]
    unfold BeamcCore.MachVerify.abi.CTX_OFF_X_REGS
    first | rfl | decide | simp
  have e19 : i19.val = j.val := by
    rw [← h19]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨z, hz, hzv⟩ := BeamcProofs.umul_ok 8#u64 i19 (by rw [e19]; scalar_tac)
  rw [h20] at hz
  have ez := Result.ok_injective hz
  subst ez
  obtain ⟨z2, hz2, hz2v⟩ := BeamcProofs.uadd_ok i18 i20 (by rw [e18, hzv, e19]; scalar_tac)
  rw [hoff] at hz2
  have ez2 := Result.ok_injective hz2
  subst ez2
  rw [bv_ofNat_iff, hz2v, e18, hzv, e19]
  simp
  omega

theorem tail_mfa_loop (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k mend : Usize}
    {args : Slice ssa.ValId} :
    ∀ j ok1, mach_verify.cert.tail_mfa_row_loop x.a.sp x.a.ret x.a.ctx x.a.heap x.a.ra
      x.a.ra_push x.a.lr x.a.c_args x.a.csrs x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
      x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
      x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame
      x.save x.label_at x.block_row x.cert i args k mend j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → q < args.val.length →
        tailMfaArg (absFx x arch) i.val k.val mend.val args.val q = true := by
  apply loop_all_of args.val.length _ (fun j ok1 => mach_verify.cert.tail_mfa_row_loop
      x.a.sp x.a.ret x.a.ctx x.a.heap x.a.ra x.a.ra_push x.a.lr x.a.c_args x.a.csrs x.f
      x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size
      x.mf.saved_csr_mask x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints
      x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row
      x.cert i args k mend j ok1)
  · intro j ok1 r hge h
    unfold mach_verify.cert.tail_mfa_row_loop at h
    simp only [Slice.len] at h
    split at h
    · rw [if_neg (by scalar_tac)] at h
      simpa using h.symm
    · simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.tail_mfa_row_loop at h
    simp only [Slice.len] at h
    cases ok1
    · simp at h
    simp only [↓reduceIte] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := loc_ok' (arch := arch) asc ho
    obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    have hb1' := ty_is_ok (arch := arch) hb1
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, a1, add_one_ok hj1, h, fun ht => ?_⟩
    subst ht
    cases b1
    · simp at ha1
    cases here
    · simp at ha1
    refine ⟨rfl, ?_⟩
    cases o with
    | none => simp at hhere
    | some l =>
      simp only at hhere
      obtain ⟨sq, hsq, hhere⟩ := bind_ok_iff.mp hhere
      have hsq' := x_src_ok hsq
      obtain ⟨s1, hs1, hhere⟩ := bind_ok_iff.mp hhere
      have hs1' := msrc_ok ar hs1
      obtain ⟨s2, hs2, hhere⟩ := bind_ok_iff.mp hhere
      have hs2' := src_of_vloc_ok hs2
      have e := src_eq_ok hhere
      have e' : s1 = s2 := by simpa using e.symm
      have hloc : (absFx x arch).loc i.val vi = some (vlocAbs l) := by rw [← ho']; rfl
      simp only [tailMfaArg, List.getElem?_eq_getElem hvl, ← hvv, ← hb1', Bool.true_and, hloc,
        decide_eq_true_eq]
      rw [← hs2', ← e', hs1', hsq']

theorem tail_mfa_loop_start {i k mend j : Usize} {args : Slice ssa.ValId} {ok1 : Bool}
    (h : mach_verify.cert.tail_mfa_row_loop x.a.sp x.a.ret x.a.ctx x.a.heap x.a.ra
      x.a.ra_push x.a.lr x.a.c_args x.a.csrs x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
      x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
      x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame
      x.save x.label_at x.block_row x.cert i args k mend j ok1 = .ok true) : ok1 = true := by
  unfold mach_verify.cert.tail_mfa_row_loop at h
  cases ok1
  · simp at h
  · rfl

set_option maxHeartbeats 2000000 in
theorem tail_mfa_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {i : Usize} {m fu : U32}
    {args : Slice ssa.ValId}
    (h : mach_verify.cert.tail_mfa_row x prog i m fu args = .ok (.Ok ())) :
    tailMfaRow (absFx x arch) prog.atom_table.val i.val m.val fu.val args.val = true := by
  unfold mach_verify.cert.tail_mfa_row at h
  simp only [lift, bind_ok, alloc.vec.Vec.len] at h
  by_cases hm1 : (UScalar.cast .Usize m : Usize) ≥ Usize.ofNatCore prog.atom_table.val.length (by scalar_tac)
  · rw [if_pos hm1] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hm1] at h
  by_cases hf1 : (UScalar.cast .Usize fu : Usize) ≥ Usize.ofNatCore prog.atom_table.val.length (by scalar_tac)
  · rw [if_pos hf1] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hf1] at h
  obtain ⟨sm, hsm, h⟩ := bind_ok_iff.mp h
  obtain ⟨hsml, hsmv⟩ := vec_index_ok hsm
  obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
  obtain ⟨sf, hsf, h⟩ := bind_ok_iff.mp h
  obtain ⟨hsfl, hsfv⟩ := vec_index_ok hsf
  obtain ⟨s3, hs3, h⟩ := bind_ok_iff.mp h
  obtain ⟨bb, hbb, h⟩ := bind_ok_iff.mp h
  have hbb' := f0_builtin_ok (atoms := prog.atom_table.val) (mi := m.val) (fi := fu.val)
    (by rw [hsmv]; simp at hsml ⊢; try exact List.getElem?_eq_getElem hsml)
    (by rw [hsfv]; simp at hsfl ⊢; try exact List.getElem?_eq_getElem hsfl) hs1 hs3 hbb
  cases bb
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨op, hop, h⟩ := bind_ok_iff.mp h
  have hop' := packed_mfa_ok hop
  cases op with
  | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  | some p =>
  simp only at h
  obtain ⟨i9, hi9, h⟩ := bind_ok_iff.mp h
  have hi9' := op_at_ok (arch := arch) hi9
  try simp only [lift, bind_ok] at h
  obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
  have hk : (UScalar.cast .Usize i9 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi9'
  have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
    rw [← hk]; simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  have ho1' := op_ok ho1
  obtain ⟨tk, htk, h⟩ := bind_ok_iff.mp h
  obtain ⟨i10, hi10, h⟩ := bind_ok_iff.mp h
  have hi10v := add_one_ok hi10
  obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
  have ho2' := op_ok ho2
  obtain ⟨⟨ac, cmpok⟩, hcmp, h⟩ := bind_ok_iff.mp h
  have hac : ac = x.a := by
    cases o2 with
    | none => simp at hcmp; exact hcmp.1.symm
    | some mo =>
      cases mo <;> simp at hcmp <;> (try exact hcmp.1.symm)
      split at hcmp
      · obtain ⟨b1, hb1, hcmp⟩ := bind_ok_iff.mp hcmp
        simp at hcmp; exact hcmp.1.symm
      · simp at hcmp; exact hcmp.1.symm
  subst hac
  have hxa : ({ x with a := x.a } : RFx) = x := rfl
  try simp only [hxa] at h
  obtain ⟨i11, hi11, h⟩ := bind_ok_iff.mp h
  have hi11v : i11.val = mend.val + 2 := by
    have e := UScalar.add_equiv mend 2#usize; rw [hi11] at e; simpa using e.2.1
  obtain ⟨o3, ho3, h⟩ := bind_ok_iff.mp h
  have ho3' := op_ok ho3
  obtain ⟨cold, hcold, h⟩ := bind_ok_iff.mp h
  cases tk
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases cmpok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  by_cases hcn : cold = mach_verify.cert.NONE
  · rw [if_neg (by simp [hcn])] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos (by simpa using hcn)] at h
  -- the three ops after the moves
  obtain ⟨th, sp, hth, hthv⟩ : ∃ th sp, o1 = some (.CallFunc th sp) ∧ th.val = applyMfaPackedId := by
    cases o1 with
    | none => simp at htk
    | some mo =>
      cases mo <;> simp at htk
      rename_i th sp
      obtain ⟨v, hv, htk⟩ := bind_ok_iff.mp htk
      have := amp_func_id hv
      simp at htk
      exact ⟨th, sp, rfl, by rw [htk, this]⟩
  obtain ⟨ca, imm, hci, hca, himm⟩ : ∃ ca imm, o2 = some (.CmpRI ca imm) ∧ ca = x.a.ret ∧
      imm.val = 0 := by
    cases o2 with
    | none => simp at hcmp
    | some mo =>
      cases mo <;> simp at hcmp
      rename_i ca imm
      split at hcmp
      · rename_i hz
        obtain ⟨b1, hb1, hcmp⟩ := bind_ok_iff.mp hcmp
        simp at hcmp; subst hcmp
        split at hb1
        · rename_i he; exact ⟨ca, _, rfl, he, by first | rfl | simp | decide⟩
        · simp at hb1
      · simp at hcmp
  obtain ⟨cl, hcl, hclv⟩ : ∃ cl, o3 = some (.Jcc .Eq cl) ∧
      cold.val = labelPos (absFx x arch).labels cl.val := by
    cases o3 with
    | none => simp at hcold; exact absurd hcold.symm hcn
    | some mo =>
      cases mo <;> simp at hcold <;> (try exact absurd hcold.symm hcn)
      rename_i c l
      cases c <;> simp at hcold <;> (try exact absurd hcold.symm hcn)
      exact ⟨l, rfl, label_pos_ok hcold⟩
  obtain ⟨i12, hi12, h⟩ := bind_ok_iff.mp h
  have hi12v : i12.val = mend.val + 3 := by
    have e := UScalar.add_equiv mend 3#usize; rw [hi12] at e; simpa using e.2.1
  obtain ⟨o4, ho4, h⟩ := bind_ok_iff.mp h
  have ho4' := exit_ops_ok (arch := arch) ho4
  cases o4 with
  | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  | some kt =>
  simp only at h
  obtain ⟨o5, ho5, h⟩ := bind_ok_iff.mp h
  have ho5' := op_ok ho5
  obtain ⟨⟨ac1, tok⟩, htok, h⟩ := bind_ok_iff.mp h
  have hac1 : ac1 = x.a := by
    cases o5 with
    | none => simp at htok; exact htok.1.symm
    | some mo =>
      cases mo <;> simp at htok <;> (try exact htok.1.symm)
      obtain ⟨b1, hb1, htok⟩ := bind_ok_iff.mp htok
      simp at htok; exact htok.1.symm
  subst hac1
  have hxe : (mach_verify.cert.Fx.mk x.a x.f x.mf x.frame x.save x.label_at x.block_row
      x.cert) = x := rfl
  try simp only [hxe] at h
  obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
  obtain ⟨ha1l, ha1v⟩ := vec_index_ok ha1
  obtain ⟨s5, hs5, h⟩ := bind_ok_iff.mp h
  have hs5' := msrc_ok ar hs5
  obtain ⟨pk, hpk, h⟩ := bind_ok_iff.mp h
  have hpk' := src_eq_ok hpk
  obtain ⟨aok, haok, h⟩ := bind_ok_iff.mp h
  obtain ⟨c0, hc0, h⟩ := bind_ok_iff.mp h
  have hc0v := add_one_ok hc0
  rw [u32_usize] at hc0v
  obtain ⟨ce, hce, h⟩ := bind_ok_iff.mp h
  have hcev : ce.val = movesEnd x.mf.ops.val c0.val := by
    simpa [alloc.vec.Vec.deref] using moves_end_ok hce
  obtain ⟨kret, hkret, h⟩ := bind_ok_iff.mp h
  have hkret' := exit_ops_ok (arch := arch) hkret
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := moves_ok_ok ar hb1
  obtain ⟨cok, hcok, h⟩ := bind_ok_iff.mp h
  obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
  have hb2' := moves_ok_ok ar hb2
  cases b2
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases tok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases pk
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases aok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases cok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
  have hb3' := call_cert_ok ar hb3
  cases b3
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
  cases b4
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  have hb4' := roots_in_frame_ok (arch := arch) hb4
  obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
  have hb5' := ra_frame_ok ar hb5
  cases b5
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  -- the loop's start value is `args.len() <= CTX_X_REG_COUNT`
  have hl16 : args.val.length ≤ 16 := by
    have := tail_mfa_loop_start haok
    unfold BeamcCore.MachVerify.abi.CTX_X_REG_COUNT at this
    simp [Slice.len] at this
    scalar_tac
  have hargs := (tail_mfa_loop (arch := arch) ar asc 0#usize _ haok).2
  have htj : isTailJmpRet (absFx x arch) kt.val = true := by
    unfold isTailJmpRet
    rw [absFx_ops, ← ho5']
    cases o5 with
    | none => simp at htok
    | some mo =>
      cases mo <;> simp at htok
      obtain ⟨b1, hb1, htok⟩ := bind_ok_iff.mp htok
      simp at htok
      split at hb1
      · rename_i he; simp [he, ar.ret]
      · simp at hb1; subst hb1; simp at htok
  -- the cold fragment
  obtain ⟨hcm, hcs, kr, hkr, hkrr⟩ : (absFx x arch).movesOk c0.val ce.val = true ∧
      (absFx x arch).msrc c0.val ce.val (.reg arch.retReg) = .imm theNonValue ∧
      ∃ kr, kret = some kr ∧ x.mf.ops.val[kr.val]? = some .Ret := by
    try simp only [hxe] at hcok
    cases b1
    · simp at hcok
    simp only [↓reduceIte] at hcok
    obtain ⟨s7, hs7, hcok⟩ := bind_ok_iff.mp hcok
    have hs7' := msrc_ok ar hs7
    obtain ⟨b7, hb7, hcok⟩ := bind_ok_iff.mp hcok
    have e := src_eq_ok hb7
    cases b7
    · simp at hcok
    simp only [↓reduceIte] at hcok
    have e' : s7 = .Imm BeamcCore.MachVerify.abi.TERM_THE_NON_VALUE := by simpa using e.symm
    refine ⟨hb1'.symm, ?_, ?_⟩
    · rw [e'] at hs7'
      simp [srcAbs, tnv_bv, ar.ret] at hs7'
      exact hs7'.symm
    · cases kret with
      | none => simp at hcok
      | some kr =>
        simp only at hcok
        obtain ⟨o6, ho6, hcok⟩ := bind_ok_iff.mp hcok
        have ho6' := op_ok ho6
        refine ⟨kr, rfl, ?_⟩
        rw [← ho6']
        cases o6 with
        | none => simp at hcok
        | some mo => cases mo <;> simp at hcok <;> rfl
  have hlen' : (Slice.len args).val = args.val.length := by simp [Slice.len]
  rw [hlen'] at hbb' hop'
  have hpm : packedMfa m.val fu.val args.val.length = some p.val := by rw [← hop']; rfl
  have hops0 : x.mf.ops.val[movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)]? =
      some (.CallFunc th sp) := by rw [← hmv, ← ho1', hth]
  have hops1 : x.mf.ops.val[movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) + 1]? =
      some (.CmpRI ca imm) := by rw [← hmv, ← hi10v, ← ho2', hci]
  have hops2 : x.mf.ops.val[movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) + 2]? =
      some (.Jcc .Eq cl) := by rw [← hmv, ← hi11v, ← ho3', hcl]
  have hex3 : (absFx x arch).exitOps (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) + 3) =
      some kt.val := by rw [← hmv, ← hi12v, ← ho4']; rfl
  have hca1 : arch.cArgs[1]? = some a1.val := by
    rw [← ar.cArgs, ha1v]; simp
    exact ⟨_, List.getElem?_eq_getElem ha1l, rfl⟩
  have himm0 : imm.bv = 0 := by
    have : imm = 0#i32 := IScalar.eq_of_val_eq (by simpa using himm)
    subst this; rfl
  have hcl' : labelPos (absFx x arch).labels cl.val ≠ NONE := by
    rw [← hclv]; intro c; apply hcn; apply UScalar.eq_of_val_eq
    simpa [mach_verify.cert.NONE, NONE, U32.rMax] using c
  have hpk2 : (absFx x arch).msrc ((absFx x arch).opAtR i.val)
      (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) (.reg a1.val) =
      .imm (BitVec.ofNat 64 p.val) := by
    have e : s5 = .Imm p := by simpa using hpk'.symm
    rw [e] at hs5'
    rw [← hmv, ← hk, show (Src.reg a1.val : Src) = srcAbs (.Reg a1) from rfl, ← hs5']
    simp [srcAbs]
  have hall : (List.range args.val.length).all (tailMfaArg (absFx x arch) i.val
      ((absFx x arch).opAtR i.val) (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val))
      args.val) = true := by
    simp only [List.all_eq_true, List.mem_range]; intro j hj
    have := hargs j (Nat.zero_le _) hj
    rw [hk, hmv] at this; exact this
  have hcoldf : tailMfaCold (absFx x arch) (labelPos (absFx x arch).labels cl.val) = true := by
    have hc0' : labelPos (absFx x arch).labels cl.val + 1 = c0.val := by rw [hc0v, hclv]
    unfold tailMfaCold
    rw [hc0', absFx_ops, ← hcev]
    have hex : (absFx x arch).exitOps ce.val = some kr.val := by rw [← hkret', hkr]; rfl
    simp [hcm, hcs, hex, hkrr]
  have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
      (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) = true := by
    rw [← hmv, ← hk]; exact hb2'.symm
  have hcc : (absFx x arch).callCert (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) 16 =
      true := by rw [← hmv]; exact hb3'.symm
  simp only [tailMfaRow, absFx_ops, absFx_arch, hpm, hops0, hops1, hops2, hex3, hca1, ← hbb',
    hthv, hca, ← ar.ret, himm0, hcl', htj, hpk2, hl16, hall, hcoldf, hmo, hcc, hb4', ← hb5',
    decide_true, ne_eq, not_false_eq_true, Bool.true_and, Bool.and_true]

/-! ## `tail_bif_row`, `tail_bif_direct_row` -/

theorem cbd_func_id {v : U32}
    (h : BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.func_id
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.CallBifDirect = .ok v) :
    v.val = bifDirectId := by
  have c25 : ∀ p, (UScalar.cast .U32 (Usize.ofNatCore 25 p) : U32) = 25#u32 := fun p => by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [Usize.ofNatCore] <;> decide)]
    first | rfl | simp [Usize.ofNatCore]
  have s1 : (25#u32 - 1#u32 : Result U32) = .ok 24#u32 := rfl
  have s2 : (core.num.U32.MAX - 24#u32 : Result U32) = .ok 4294967271#u32 := by
    first | rfl | (unfold core.num.U32.MAX; rfl) | decide
  have dv : (IScalar.hcast .U32
      (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant
        .CallBifDirect) : U32) = 20#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IScalar.hcast_val_eq]
    first
      | rfl
      | simp [BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]
      | (simp [BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]; rfl)
  have s3 : (4294967271#u32 + 20#u32 : Result U32) = .ok 4294967291#u32 := rfl
  have e : BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.func_id
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.CallBifDirect = .ok 4294967291#u32 := by
    unfold BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.func_id
      BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID
      BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.ALL
    simp [lift, read_discriminant, Array.to_slice, Slice.len]
    simp only [c25, s1, bind_ok, s2, dv, s3]
  rw [e] at h
  have := Result.ok_injective h
  subst this
  rfl

/-- `first_of_name`'s loop: accepting means no atom from `j` below `f` has `atoms[f]`'s name. -/
theorem first_of_name_loop_ok {atoms : Slice String} {f : Usize} :
    ∀ k (j : Usize) (ok1 : Bool), f.val - j.val = k →
      mach_verify.cert.first_of_name_loop atoms f ok1 j = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → q < f.val → atoms.val[q]? ≠ atoms.val[f.val]? := by
  intro k
  induction k with
  | zero =>
    intro j ok1 hk h
    unfold mach_verify.cert.first_of_name_loop at h
    cases ok1
    · simp at h
    simp only [↓reduceIte] at h
    rw [if_neg (by scalar_tac)] at h
    exact ⟨rfl, fun q hq hq' => by omega⟩
  | succ k ih =>
    intro j ok1 hk h
    unfold mach_verify.cert.first_of_name_loop at h
    cases ok1
    · simp at h
    simp only [↓reduceIte] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
    obtain ⟨a, ha, h⟩ := bind_ok_iff.mp h
    obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
    obtain ⟨s3, hs3, h⟩ := bind_ok_iff.mp h
    simp only [BeamcCore.MachVerify.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at hs2 hs3
    obtain rfl := Result.ok_injective hs2
    obtain rfl := Result.ok_injective hs3
    obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
    obtain ⟨ok2, hok2, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    have hj1v := add_one_ok hj1
    obtain ⟨hok, hrest⟩ := ih j1 ok2 (by omega) h
    obtain ⟨hsl, hsv⟩ := slice_index_ok' hs
    obtain ⟨hs1l, hs1v⟩ := slice_index_ok' hs1
    have hcne : c ≠ 0#i32 := by
      intro hc0
      rw [if_pos hc0] at hok2
      have := Result.ok_injective hok2
      rw [← this] at hok; cases hok
    refine ⟨rfl, fun q hq hq' => ?_⟩
    rcases Nat.eq_or_lt_of_le hq with e | e
    · subst e
      rw [List.getElem?_eq_getElem hsl, List.getElem?_eq_getElem hs1l]
      intro heq
      apply hcne
      simp only [Option.some.injEq] at heq
      rw [keys_cmp_zero hc, deref_val ha, deref_val hb, hsv, hs1v]
      exact congrArg _ heq
    · exact hrest q (by omega) hq'

theorem first_of_name_ok {atoms : Slice String} {f : Usize}
    (h : mach_verify.cert.first_of_name atoms f = .ok true) :
    firstOfName atoms.val f.val = true := by
  unfold mach_verify.cert.first_of_name at h
  obtain ⟨hok, hall⟩ := first_of_name_loop_ok _ 0#usize _ rfl h
  have hf : f.val < atoms.val.length := by
    have : (f < Slice.len atoms) = True := by simpa using hok
    simp [Slice.len] at hok; scalar_tac
  simp only [firstOfName, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨hf, fun j hj => hall j (Nat.zero_le _) hj⟩

/-- A row of the extracted `MFA_ROWS` names the registry row `t`. -/
def MfaRowOf (e : abi_names.direct_bif.MfaRow) (t : String × String × Nat) : Prop :=
  e.module.val = beamc_core.utf8Bytes t.1 ∧ e.function.val = beamc_core.utf8Bytes t.2.1 ∧
    e.arity.val = t.2.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
/-- **The extracted `MFA_ROWS` is `directBifMfas`, row for row** (INST-BIFKEY: both read off
`direct_bif.rs`'s rows, `gen-direct-bif.py --check`). -/
theorem mfa_rows_index {i : Usize} (hi : i.val < BeamcProofs.Top.directBifMfas.length) :
    ∃ e, Array.index_usize abi_names.direct_bif.MFA_ROWS i = .ok e ∧
      ∃ t, BeamcProofs.Top.directBifMfas[i.val]? = some t ∧ MfaRowOf e t := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, abi_names.direct_bif.MFA_ROWS,
    Array.make_val]
  generalize i.val = k at hi ⊢
  have hlen : BeamcProofs.Top.directBifMfas.length = 309 := by
    simp [BeamcProofs.Top.directBifMfas]
  rw [hlen] at hi
  interval_cases k <;>
    exact ⟨_, rfl, _, rfl, by
      refine ⟨?_, ?_, rfl⟩ <;> first | rfl | decide +kernel⟩

/-- `mfa_names_row` accepting: the row names `sm:sf/n`. -/
theorem mfa_names_row_ok {e : abi_names.direct_bif.MfaRow} {t : String × String × Nat}
    {sm sf : String} {s1 s3 : Str} {n : Usize} (row : MfaRowOf e t)
    (v1 : s1.val = beamc_core.utf8Bytes sm) (v3 : s3.val = beamc_core.utf8Bytes sf)
    (h : mach_verify.cert.mfa_names_row e s1 s3 n = .ok true) :
    t = (sm, sf, n.val) := by
  obtain ⟨rm, rf, ra⟩ := row
  unfold mach_verify.cert.mfa_names_row at h
  simp only [lift, bind_ok, BeamcCore.MachVerify.core.str.Str.as_bytes,
    _root_.core.str.Str.as_bytes] at h
  split at h
  · rename_i ha
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain rfl := Result.ok_injective ha1
    obtain ⟨a2, ha2, h⟩ := bind_ok_iff.mp h
    obtain rfl := Result.ok_injective ha2
    obtain ⟨c1, hc1, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i hc10
      obtain ⟨a3, ha3, h⟩ := bind_ok_iff.mp h
      obtain rfl := Result.ok_injective ha3
      obtain ⟨a4, ha4, h⟩ := bind_ok_iff.mp h
      obtain rfl := Result.ok_injective ha4
      obtain ⟨c2, hc2, h⟩ := bind_ok_iff.mp h
      have hc20 : c2 = 0#i32 := by simpa using h
      have e1 := (str_cmp_iff rm v1 hc1).mp hc10
      have e2 := (str_cmp_iff rf v3 hc2).mp hc20
      have e3 : t.2.2 = n.val := by
        rw [← ra, ← ha]
        exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).symm
      obtain ⟨t1, t2, t3⟩ := t
      simp only at e1 e2 e3
      rw [e1, e2, e3]
    · simp at h
  · simp at h

set_option maxRecDepth 100000 in
/-- `direct_key_names` accepting: the mirror's `directKeyNames`. -/
theorem direct_key_names_ok {atoms : Slice String} {m f : U32} {n : Usize} {w : U64}
    (h : mach_verify.cert.direct_key_names atoms m f n w = .ok true) :
    directKeyNames atoms.val m.val f.val n.val w.bv = true := by
  unfold mach_verify.cert.direct_key_names at h
  have hlim : abi_names.direct_bif.MODULE_LIMIT = .ok 1048576#u32 := by
    unfold abi_names.direct_bif.MODULE_LIMIT abi_names.direct_bif.MODULE_BITS
    first | rfl | decide | simp
  rw [hlim] at h
  simp only [bind_ok, lift] at h
  have hl : (UScalar.cast .U64 (1048576#u32 : U32) : U64) = 1048576#u64 :=
    UScalar.eq_of_val_eq (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide))
  rw [hl] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1v : i1.val = w.val / 1048576 := by
    obtain ⟨z, hz, ez⟩ := UScalar.div_spec w (y := 1048576#u64) (by decide)
    rw [hi1] at hz; cases Result.ok_injective hz; rw [ez]; rfl
  generalize hid : (UScalar.cast .Usize i1 : Usize) = id at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2v : i2 = 4294967296#u64 := by
    simp (disch := decide) only [BeamcProofs.ushl_lit] at hi2
    have := Result.ok_injective hi2; rw [← this]; rfl
  subst hi2v
  split at h
  · simp at h
  rename_i hw
  have hw' : w.val < 2 ^ 32 := by have := hw; scalar_tac
  obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
  have hi3v : i3.val = w.val % 1048576 := by
    have e := UScalar.rem_spec w (y := 1048576#u64) (by decide)
    rw [hi3] at e
    simpa using e
  split at h
  · simp at h
  rename_i hne
  have hmod : w.val % 1048576 = m.val := by
    have : i3.val = m.val := by simpa using hne
    rw [← hi3v, this]
  split at h
  · simp at h
  rename_i hidl
  have hidv : id.val = w.val / 1048576 := by
    rw [← hid, ← hi1v]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlen : BeamcProofs.Top.directBifMfas.length = 309 := rfl
  have hidlt : id.val < BeamcProofs.Top.directBifMfas.length := by
    have : ¬ id.val ≥ 309 := by
      intro c; apply hidl
      unfold abi_names.direct_bif.MFAS_COUNT; scalar_tac
    omega
  obtain ⟨mr, hmr, h⟩ := bind_ok_iff.mp h
  obtain ⟨e, he, t, ht, row⟩ := mfa_rows_index hidlt
  rw [he] at hmr
  obtain rfl := Result.ok_injective hmr
  obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
  obtain ⟨hsl, hsv⟩ := slice_index_ok' hs
  obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
  obtain ⟨hs2l, hs2v⟩ := slice_index_ok' hs2
  obtain ⟨s3, hs3, h⟩ := bind_ok_iff.mp h
  have ht' := mfa_names_row_ok row (deref_val hs1) (deref_val hs3) h
  subst ht'
  have hsm : atoms.val[m.val]? = some s := by
    rw [← u32_usize m, hsv]; exact List.getElem?_eq_getElem hsl
  have hsf : atoms.val[f.val]? = some s2 := by
    rw [← u32_usize f, hs2v]; exact List.getElem?_eq_getElem hs2l
  have hwbv : w.bv.toNat = w.val := rfl
  have hkey : BeamcProofs.Top.directBifMfas[w.bv.toNat / 2 ^ BeamcProofs.Top.directBifModuleBits]? =
      some (s, s2, n.val) := by
    rw [hwbv, show BeamcProofs.Top.directBifModuleBits = 20 from rfl,
      show w.val / 2 ^ 20 = id.val by rw [hidv]; rfl]
    exact ht
  unfold directKeyNames
  rw [hkey]
  simp only [hsm, hsf, hwbv, show BeamcProofs.Top.directBifModuleBits = 20 from rfl,
    decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hw', by omega⟩

/-- `tail_bif_direct_row`'s argument loop on `x`'s fields. -/
theorem tail_bif_loop (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k mend : Usize}
    {args : Slice ssa.ValId} :
    ∀ j ok1, mach_verify.cert.tail_bif_direct_row_loop x.a.sp x.a.ret x.a.ctx x.a.heap x.a.ra
      x.a.ra_push x.a.lr x.a.c_args x.a.csrs x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
      x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
      x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame
      x.save x.label_at x.block_row x.cert i args k mend j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → q < args.val.length →
        tailBifArg (absFx x arch) i.val k.val mend.val args.val q = true := by
  apply loop_all_of args.val.length _ (fun j ok1 => mach_verify.cert.tail_bif_direct_row_loop
      x.a.sp x.a.ret x.a.ctx x.a.heap x.a.ra x.a.ra_push x.a.lr x.a.c_args x.a.csrs x.f
      x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size
      x.mf.saved_csr_mask x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints
      x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row
      x.cert i args k mend j ok1)
  · intro j ok1 r hge h
    unfold mach_verify.cert.tail_bif_direct_row_loop at h
    simp only [Slice.len] at h
    split at h
    · rw [if_neg (by scalar_tac)] at h
      simpa using h.symm
    · simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.tail_bif_direct_row_loop at h
    simp only [Slice.len] at h
    cases ok1
    · simp at h
    simp only [↓reduceIte] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := loc_ok' (arch := arch) asc ho
    obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    have hb1' := ty_is_ok (arch := arch) hb1
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, a1, add_one_ok hj1, h, fun ht => ?_⟩
    subst ht
    cases b1
    · simp at ha1
    cases here
    · simp at ha1
    refine ⟨rfl, ?_⟩
    cases o with
    | none => simp at hhere
    | some l =>
      simp only at hhere
      obtain ⟨i18, hi18, hhere⟩ := bind_ok_iff.mp hhere
      have hi18v : i18.val = 2 + j.val := by
        have e := UScalar.add_equiv 2#usize j; rw [hi18] at e; simpa using e.2.1
      obtain ⟨r, hr, hhere⟩ := bind_ok_iff.mp hhere
      obtain ⟨hrl, hrv⟩ := vec_index_ok hr
      obtain ⟨s1, hs1, hhere⟩ := bind_ok_iff.mp hhere
      have hs1' := msrc_ok ar hs1
      obtain ⟨s2, hs2, hhere⟩ := bind_ok_iff.mp hhere
      have hs2' := src_of_vloc_ok hs2
      have e := src_eq_ok hhere
      have e' : s1 = s2 := by simpa using e.symm
      have hloc : (absFx x arch).loc i.val vi = some (vlocAbs l) := by rw [← ho']; rfl
      have hca : arch.cArgs[2 + j.val]? = some r.val := by
        rw [← ar.cArgs, ← hi18v, hrv]; simp
        exact ⟨_, List.getElem?_eq_getElem hrl, rfl⟩
      simp only [tailBifArg, List.getElem?_eq_getElem hvl, ← hvv, absFx_arch, hca, ← hb1',
        Bool.true_and, hloc, decide_eq_true_eq]
      rw [← hs2', ← e', hs1']
      rfl

set_option maxHeartbeats 2000000 in
theorem tail_bif_direct_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {i : Usize} {m fu : U32}
    {args : Slice ssa.ValId}
    (h : mach_verify.cert.tail_bif_direct_row x prog i m fu args = .ok (.Ok ())) :
    tailBifDirectRow (absFx x arch) prog.atom_table.val i.val m.val fu.val args.val = true := by
  unfold mach_verify.cert.tail_bif_direct_row at h
  simp only [lift, bind_ok, alloc.vec.Vec.len] at h
  by_cases hm1 : (UScalar.cast .Usize m : Usize) ≥ Usize.ofNatCore prog.atom_table.val.length (by scalar_tac)
  · rw [if_pos hm1] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hm1] at h
  by_cases hf1 : (UScalar.cast .Usize fu : Usize) ≥ Usize.ofNatCore prog.atom_table.val.length (by scalar_tac)
  · rw [if_pos hf1] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_neg hf1] at h
  obtain ⟨sm, hsm, h⟩ := bind_ok_iff.mp h
  obtain ⟨hsml, hsmv⟩ := vec_index_ok hsm
  obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
  obtain ⟨sf, hsf, h⟩ := bind_ok_iff.mp h
  obtain ⟨hsfl, hsfv⟩ := vec_index_ok hsf
  obtain ⟨s3, hs3, h⟩ := bind_ok_iff.mp h
  obtain ⟨bb, hbb, h⟩ := bind_ok_iff.mp h
  have hbb' := f0_builtin_ok (atoms := prog.atom_table.val) (mi := m.val) (fi := fu.val)
    (by rw [hsmv]; simp at hsml ⊢; try exact List.getElem?_eq_getElem hsml)
    (by rw [hsfv]; simp at hsfl ⊢; try exact List.getElem?_eq_getElem hsfl) hs1 hs3 hbb
  cases bb
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨bf, hbf, h⟩ := bind_ok_iff.mp h
  cases bf
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  have hfirst : firstOfName prog.atom_table.val fu.val = true := by
    have := first_of_name_ok hbf
    simpa [alloc.vec.Vec.deref, u32_usize] using this
  split at h
  · simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hca1
  obtain ⟨i13, hi13, h⟩ := bind_ok_iff.mp h
  split at h
  · simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hca2
  have hcargs : 2 + args.val.length ≤ x.a.c_args.val.length := by
    simp only [Slice.len] at hca1 hca2 hi13
    have e := UScalar.sub_equiv (Usize.ofNatCore x.a.c_args.val.length (by scalar_tac))
      (Usize.ofNatCore args.val.length (by scalar_tac))
    rw [hi13] at e
    simp at e hca1 hca2
    scalar_tac
  obtain ⟨i14, hi14, h⟩ := bind_ok_iff.mp h
  have hi14' := op_at_ok (arch := arch) hi14
  obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
  have hk : (UScalar.cast .Usize i14 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi14'
  have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
    rw [← hk]; simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  have ho1' := op_ok ho1
  obtain ⟨tk, htk, h⟩ := bind_ok_iff.mp h
  cases tk
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨th, sp, hth, hthv⟩ : ∃ th sp, o1 = some (.CallFunc th sp) ∧ th.val = bifDirectId := by
    cases o1 with
    | none => simp at htk
    | some mo =>
      cases mo <;> simp at htk
      rename_i th sp
      obtain ⟨v, hv, htk⟩ := bind_ok_iff.mp htk
      have := cbd_func_id hv
      simp at htk
      exact ⟨th, sp, rfl, by rw [htk, this]⟩
  obtain ⟨i15, hi15, h⟩ := bind_ok_iff.mp h
  have hi15v := add_one_ok hi15
  obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
  have ho2' := exit_ops_ok (arch := arch) ho2
  cases o2 with
  | none => simp only at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  | some kret =>
  simp only at h
  obtain ⟨o3, ho3, h⟩ := bind_ok_iff.mp h
  have ho3' := op_ok ho3
  obtain ⟨rok, hrok, h⟩ := bind_ok_iff.mp h
  obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
  obtain ⟨ha1l, ha1v⟩ := vec_index_ok ha1
  obtain ⟨s6, hs6, h⟩ := bind_ok_iff.mp h
  have hs6' := msrc_ok ar hs6
  obtain ⟨kok, hkok, h⟩ := bind_ok_iff.mp h
  obtain ⟨aok, haok, h⟩ := bind_ok_iff.mp h
  obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
  have hb2' := moves_ok_ok ar hb2
  cases b2
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases rok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases kok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  cases aok
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
  have hb3' := call_cert_ok ar hb3
  cases b3
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
  cases b4
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [if_pos rfl] at h
  have hb4' := roots_in_frame_ok (arch := arch) hb4
  obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
  have hb5' := ra_frame_ok ar hb5
  cases b5
  · rw [if_neg (by decide)] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
  have hargs := (tail_bif_loop (arch := arch) ar asc 0#usize _ haok).2
  have hret : x.mf.ops.val[kret.val]? = some .Ret := by
    rw [← ho3']
    cases o3 with
    | none => simp at hrok
    | some mo => cases mo <;> simp at hrok <;> rfl
  obtain ⟨w, hw, hkn⟩ : ∃ w, s6 = .Imm w ∧
      directKeyNames prog.atom_table.val m.val fu.val args.val.length w.bv = true := by
    cases s6 <;> simp at hkok
    rename_i w
    refine ⟨w, rfl, ?_⟩
    have := direct_key_names_ok hkok
    simpa [alloc.vec.Vec.deref, Slice.len] using this
  have hops0 : x.mf.ops.val[movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)]? =
      some (.CallFunc th sp) := by rw [← hmv, ← ho1', hth]
  have hex1 : (absFx x arch).exitOps (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) + 1) =
      some kret.val := by rw [← hmv, ← hi15v, ← ho2']; rfl
  have hca1' : arch.cArgs[1]? = some a1.val := by
    rw [← ar.cArgs, ha1v]; simp
    exact ⟨_, List.getElem?_eq_getElem ha1l, rfl⟩
  have hkey : (absFx x arch).msrc ((absFx x arch).opAtR i.val)
      (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) (.reg a1.val) = .imm w.bv := by
    rw [hw] at hs6'
    rw [← hmv, ← hk, show (Src.reg a1.val : Src) = srcAbs (.Reg a1) from rfl, ← hs6']
    rfl
  have hcl : 2 + args.val.length ≤ arch.cArgs.length := by
    rw [← ar.cArgs]; simpa using hcargs
  have hall : (List.range args.val.length).all (tailBifArg (absFx x arch) i.val
      ((absFx x arch).opAtR i.val) (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val))
      args.val) = true := by
    simp only [List.all_eq_true, List.mem_range]; intro j hj
    have := hargs j (Nat.zero_le _) hj
    rw [hk, hmv] at this; exact this
  have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
      (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) = true := by
    rw [← hmv, ← hk]; exact hb2'.symm
  have hcc : (absFx x arch).callCert (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) 16 =
      true := by rw [← hmv]; exact hb3'.symm
  have hlen' : (Slice.len args).val = args.val.length := by simp [Slice.len]
  rw [hlen'] at hbb'
  simp only [tailBifDirectRow, absFx_ops, absFx_arch, hops0, hex1, hca1', ← hbb', hfirst, hcl,
    hthv, hret, hkey, hkn, hall, hmo, hcc, hb4', ← hb5', decide_true, Bool.true_and,
    Bool.and_true]

theorem tail_bif_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {i : Usize} {m fu : U32}
    {args : Slice ssa.ValId}
    (h : mach_verify.cert.tail_bif_row x prog i m fu args = .ok (.Ok ())) :
    tailBifRow (absFx x arch) prog.atom_table.val i.val m.val fu.val args.val = true := by
  unfold mach_verify.cert.tail_bif_row at h
  simp only [lift, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1' := op_at_ok (arch := arch) hi1
  obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
  have hk : (UScalar.cast .Usize i1 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi1'
  have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
    rw [← hk]; simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
  have hdv : d = isBifDirectCall (absFx x arch) (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) := by
    unfold isBifDirectCall
    rw [absFx_ops, ← hmv, ← ho']
    cases o with
    | none => simpa using hd.symm
    | some mo =>
      cases mo <;> simp at hd <;> (try simpa using hd.symm)
      rename_i th sp
      obtain ⟨v, hv, hd⟩ := bind_ok_iff.mp hd
      have := cbd_func_id hv
      simp at hd
      subst hd
      simp only [Option.some.injEq]
      rw [decide_eq_decide]
      constructor
      · intro e; rw [e, this]
      · intro e; exact UScalar.eq_of_val_eq (by rw [e, this])
  unfold tailBifRow
  rw [absFx_ops, ← hdv]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact tail_mfa_row_ok ar asc h
  · simp only [↓reduceIte] at h ⊢
    exact tail_bif_direct_row_ok ar asc h

/-! ## `moves_locs`, `call_safe` -/

/-- `NO_REG` as "no register to avoid". -/
def avOpt (r : U8) : Option Nat := if r.val = 255 then none else some r.val

theorem moves_locs_loop (ar : ArchRel x.a arch) (asc : RowsAscending x) {i a b : Usize}
    {avoid : U8} {r2 : RRow} :
    ∀ j ok1, mach_verify.cert.moves_locs_loop x i a b avoid r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        (let e := locAbs r2.loc.val[q]
         srcOkB (absFx x arch).frame (absFx x arch).save (Src.ofVLoc e.loc) &&
          (match Src.ofVLoc e.loc, avOpt avoid with
            | .reg r, some av => decide (r ≠ av)
            | _, _ => true) &&
          (match (absFx x arch).loc i.val e.id with
            | some l => decide ((absFx x arch).msrc a.val b.val (Src.ofVLoc e.loc) = Src.ofVLoc l)
            | none => false)) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length,
      (let e := locAbs r2.loc.val[q]
       srcOkB (absFx x arch).frame (absFx x arch).save (Src.ofVLoc e.loc) &&
        (match Src.ofVLoc e.loc, avOpt avoid with
          | .reg r, some av => decide (r ≠ av)
          | _, _ => true) &&
        (match (absFx x arch).loc i.val e.id with
          | some l => decide ((absFx x arch).msrc a.val b.val (Src.ofVLoc e.loc) = Src.ofVLoc l)
          | none => false)) = true)
    (fun j ok1 => mach_verify.cert.moves_locs_loop x i a b avoid r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.moves_locs_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.moves_locs_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hev⟩ := vec_index_ok he
      obtain ⟨sv, hsv, h⟩ := bind_ok_iff.mp h
      have hsv' := src_of_vloc_ok hsv
      obtain ⟨av, hav, h⟩ := bind_ok_iff.mp h
      obtain ⟨src, hsrc, h⟩ := bind_ok_iff.mp h
      have hsrc' := msrc_ok ar hsrc
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      have ho' := loc_ok' (arch := arch) asc ho
      obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
      obtain ⟨bk, hbk, h⟩ := bind_ok_iff.mp h
      have hbk' := src_ok_ok hbk
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      subst ht
      cases bk
      · simp at ho2
      cases av
      · simp at ho2
      cases here
      · simp at ho2
      simp at ho2; subst ho2
      refine ⟨rfl, fun hq => ?_⟩
      rw [← hev]
      simp only [locAbs]
      simp only [← hsv']
      have hsok : srcOkB (absFx x arch).frame (absFx x arch).save (srcAbs sv) = true := by
        rw [absFx_frame, absFx_save, ← hbk']
      have havd : (match srcAbs sv, avOpt avoid with
          | .reg r, some av => decide (r ≠ av)
          | _, _ => true) = true := by
        cases sv <;> simp [srcAbs] at hav ⊢
        rename_i r
        unfold avOpt
        by_cases hn : avoid.val = 255
        · simp [hn]
        · simp only [hn, if_false]
          have hn' : ¬ (avoid.val = (mach_verify.cert.NO_REG : U8).val) := by
            intro c; apply hn; rw [c]; simp [mach_verify.cert.NO_REG]; try rfl
          have := hav hn'
          simpa using this
      have hloc : (match (absFx x arch).loc i.val e.id with
          | some l => decide ((absFx x arch).msrc a.val b.val (srcAbs sv) = Src.ofVLoc l)
          | none => false) = true := by
        cases o with
        | none => simp at hhere
        | some l =>
          simp only at hhere
          obtain ⟨s1, hs1, hhere⟩ := bind_ok_iff.mp hhere
          have hs1' := src_of_vloc_ok hs1
          have eq := src_eq_ok hhere
          have e' : src = s1 := by simpa using eq.symm
          have hl : (absFx x arch).loc i.val e.id = some (vlocAbs l) := by rw [← ho']; rfl
          rw [hl]
          simp only [decide_eq_true_eq]
          rw [← hsrc', ← hs1', e']
      simp only [hsok, havd, hloc, Bool.and_self])
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

theorem moves_locs_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i i2 a b : Usize}
    {avoid : U8} (h : mach_verify.cert.moves_locs x i i2 a b avoid = .ok true) :
    movesLocsB (absFx x arch) i.val i2.val a.val b.val (avOpt avoid) = true := by
  unfold mach_verify.cert.moves_locs at h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := row_ok (arch := arch) ho
  cases o with
  | none => simp at h
  | some r =>
    simp only at h
    have hl := (moves_locs_loop (arch := arch) ar asc 0#usize true h).2
    unfold movesLocsB
    rw [← ho']
    simp only [Option.map_some, rowAbs, List.all_map, List.all_eq_true, Function.comp_apply]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he
    exact hl q (Nat.zero_le _) hq

theorem imm_stable_ok {w : U64} {b : Bool} (h : mach_verify.cert.imm_stable w = .ok b) :
    b = decide (w.val % 4 = 3) := by
  unfold mach_verify.cert.imm_stable at h
  simp only [lift, bind_ok, Result.ok.injEq] at h
  subst h
  have : (w &&& 3#u64).val = w.val % 4 := by
    rw [UScalar.val_and, show (3#u64 : U64).val = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro e; rw [← this, e]; rfl
  · intro e; apply UScalar.eq_of_val_eq; rw [this, e]; rfl

theorem call_safe_ok (ar : ArchRel x.a arch) {rs : Slice abi.StackMapRoot} {id : U32} {c : RSrc}
    {b : Bool} (h : mach_verify.cert.call_safe x rs id c = .ok b) :
    b = callSafeB (absFx x arch) (rs.val.filterMap (rootAbs arch.csrs)) id (srcAbs c) := by
  unfold mach_verify.cert.call_safe at h
  obtain ⟨term, hterm, h⟩ := bind_ok_iff.mp h
  have ht := ty_is_ok (arch := arch) hterm
  cases c with
  | Reg r =>
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have hcs : arch.csrs = (alloc.vec.Vec.deref x.a.csrs).val.map (·.val) := by
      rw [← ar.csrs]; simp [alloc.vec.Vec.deref]
    simp only [callSafeB, srcAbs, absFx_arch, ← ht]
    rcases index_u8_ok ho with ⟨rfl, hm⟩ | ⟨q, rfl, hq⟩
    · simp only [Result.ok.injEq] at h
      subst h
      have hm' : r.val ∉ arch.csrs := by rw [hcs]; exact hm
      simp [hm']
    · simp only at h
      obtain ⟨root, hroot, h⟩ := bind_ok_iff.mp h
      have hr := root_has_ok hroot
      simp only [Bool.false_eq_true, if_false] at hr
      rw [← hcs] at hq
      have hmem : r.val ∈ arch.csrs := List.mem_of_getElem? hq
      have hiff := mem_rootAbs_reg ar.csrsNodup rs.val hq
      cases term <;>
        simp only [Bool.false_eq_true, if_true, if_false, Result.ok.injEq] at h <;>
        subst h hr <;> simp [hmem, hiff]
  | Slot o =>
    obtain ⟨root, hroot, h⟩ := bind_ok_iff.mp h
    have hr := root_has_ok hroot
    obtain ⟨m8, hm8, h⟩ := bind_ok_iff.mp h
    have hm8' := urem8 hm8
    simp only [callSafeB, srcAbs, ← ht]
    subst hr
    simp only [if_true] at h ⊢
    simp only [show o.bv.toNat = o.val from rfl]
    by_cases hz : m8 = 0#u64
    · rw [if_pos hz] at h
      have h8 : o.val % 8 = 0 := by rw [← hm8', hz]; rfl
      cases term <;>
        simp only [Bool.false_eq_true, if_true, if_false, Result.ok.injEq] at h <;>
        subst h <;> simp [h8, mem_rootAbs_slot, rootAbs_slot_iff]
    · rw [if_neg hz] at h
      have h8 : o.val % 8 ≠ 0 := fun c => hz (UScalar.eq_of_val_eq (by rw [hm8', c]; rfl))
      have : b = false := by simpa using h.symm
      subst this
      simp [h8]
  | Ctxw o => simp at h; simp [← h, callSafeB, srcAbs]
  | Xw o => simp at h; simp [← h, callSafeB, srcAbs]
  | Imm w =>
    simp only [callSafeB, srcAbs, ← ht]
    cases term
    · simp at h; simp [← h]
    · simp only [↓reduceIte] at h
      have := imm_stable_ok h
      simp [this]
  | None => simp at h; simp [← h, callSafeB, srcAbs]

/-! ## `reds_cold` -/

theorem reds_cold_loop_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    {i k mend c1 c1e c2 c2e : Usize} {reds : U8} {rs : alloc.vec.Vec abi.StackMapRoot}
    {r2 : RRow} :
    ∀ j ok1, mach_verify.cert.reds_cold_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert i k mend reds c1 c1e c2 c2e rs r2 j ok1 =
        .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        redsColdLoc (absFx x arch) i.val k.val mend.val reds.val c1.val c1e.val c2.val c2e.val
          (rs.val.filterMap (rootAbs arch.csrs)) (locAbs r2.loc.val[q]) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length,
      redsColdLoc (absFx x arch) i.val k.val mend.val reds.val c1.val c1e.val c2.val c2e.val
        (rs.val.filterMap (rootAbs arch.csrs)) (locAbs r2.loc.val[q]) = true)
    (fun j ok1 => mach_verify.cert.reds_cold_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert i k mend reds c1 c1e c2 c2e rs r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.reds_cold_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.reds_cold_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hev⟩ := vec_index_ok he
      obtain ⟨l2, hl2, h⟩ := bind_ok_iff.mp h
      have hl2' := src_of_vloc_ok hl2
      obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
      have hc' := msrc_ok ar hc
      obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
      have hd' := msrc_ok ar hd
      obtain ⟨nr, hnr, h⟩ := bind_ok_iff.mp h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      have ho' := loc_ok' (arch := arch) asc ho
      obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
      obtain ⟨bk, hbk, h⟩ := bind_ok_iff.mp h
      have hbk' := src_ok_ok hbk
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      subst ht
      cases bk
      · simp at ho2
      simp only [↓reduceIte] at ho2
      obtain ⟨b1, hb1, ho2⟩ := bind_ok_iff.mp ho2
      have hb1' := call_safe_ok ar hb1
      cases b1
      · simp at ho2
      simp only [↓reduceIte] at ho2
      obtain ⟨b2, hb2, ho2⟩ := bind_ok_iff.mp ho2
      have hb2' := src_ok_ok hb2
      cases b2
      · simp at ho2
      simp only [↓reduceIte] at ho2
      obtain ⟨b3, hb3, ho2⟩ := bind_ok_iff.mp ho2
      have hb3' := src_ok_ok hb3
      cases b3
      · simp at ho2
      cases nr
      · simp at ho2
      cases here
      · simp at ho2
      simp at ho2
      refine ⟨ho2, fun hq => ?_⟩
      rw [← hev]
      have hloc : ∀ l, o = some l → (absFx x arch).loc i.val e.id = some (vlocAbs l) := by
        intro l hl; rw [← ho', hl]; rfl
      unfold redsColdLoc
      simp only [locAbs]
      simp only [← hl2', ← hc', ← hd']
      have hnot : (match srcAbs d with
          | .reg r => decide (r ≠ reds.val)
          | _ => true) = true := by
        cases d <;> simp [srcAbs] at hnr ⊢
        intro c; apply hnr; first | exact c | exact UScalar.eq_of_val_eq c
      have hh : (match (absFx x arch).loc i.val e.id with
          | some l => decide ((absFx x arch).msrc k.val mend.val (srcAbs d) = Src.ofVLoc l)
          | none => false) = true := by
        cases o with
        | none => simp at hhere
        | some l =>
          simp only at hhere
          obtain ⟨s1, hs1, hhere⟩ := bind_ok_iff.mp hhere
          have hs1' := msrc_ok ar hs1
          obtain ⟨s2, hs2, hhere⟩ := bind_ok_iff.mp hhere
          have hs2' := src_of_vloc_ok hs2
          have eq := src_eq_ok hhere
          have e' : s1 = s2 := by simpa using eq.symm
          rw [hloc l rfl]
          simp only [decide_eq_true_eq]
          rw [← hs1', ← hs2', e']
      have hb1'' : callSafeB (absFx x arch) (rs.val.filterMap (rootAbs arch.csrs)) e.id (srcAbs c) = true := by
        simpa [alloc.vec.Vec.deref] using hb1'.symm
      simp only [absFx_frame, absFx_save, ← hbk', hb1'', ← hb2', ← hb3', Bool.true_and]
      rw [Bool.and_eq_true]
      exact ⟨hnot, hh⟩)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

set_option maxHeartbeats 1000000 in
theorem reds_cold_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE) {i k mend kc p : Usize} {reds : U8}
    (h : mach_verify.cert.reds_cold x i k mend reds kc p = .ok true) :
    redsCold (absFx x arch) i.val k.val mend.val reds.val kc.val p.val = true := by
  unfold mach_verify.cert.reds_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  obtain ⟨isl, hisl, h⟩ := bind_ok_iff.mp h
  obtain ⟨c1, hc1, h⟩ := bind_ok_iff.mp h
  have hc1v := add_one_ok hc1
  obtain ⟨c1e, hc1e, h⟩ := bind_ok_iff.mp h
  have hc1ev : c1e.val = movesEnd x.mf.ops.val c1.val := by
    simpa [alloc.vec.Vec.deref] using moves_end_ok hc1e
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  have ho1' := op_ok ho1
  obtain ⟨cok, hcok, h⟩ := bind_ok_iff.mp h
  obtain ⟨c2, hc2, h⟩ := bind_ok_iff.mp h
  have hc2v := add_one_ok hc2
  obtain ⟨c2e, hc2e, h⟩ := bind_ok_iff.mp h
  have hc2ev : c2e.val = movesEnd x.mf.ops.val c2.val := by
    simpa [alloc.vec.Vec.deref] using moves_end_ok hc2e
  obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
  have ho2' := op_ok ho2
  obtain ⟨bok, hbok, h⟩ := bind_ok_iff.mp h
  obtain ⟨o3, ho3, h⟩ := bind_ok_iff.mp h
  have ho3' := op_ok ho3
  obtain ⟨bl, hbl, h⟩ := bind_ok_iff.mp h
  obtain ⟨rj, hrj, h⟩ := bind_ok_iff.mp h
  cases isl
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := moves_ok_ok ar hb1
  cases b1
  · simp at h
  cases cok
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
  have hb2' := moves_ok_ok ar hb2
  cases b2
  · simp at h
  cases bok
  · simp at h
  cases rj
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨ra, hra, h⟩ := bind_ok_iff.mp h
  have hra' := rt_align_ok' ar hra
  obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
  have hb3' := call_cert_ok ar hb3
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
  cases b4
  · simp at h
  have hb4' := roots_in_frame_ok (arch := arch) hb4
  simp only [↓reduceIte] at h
  obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
  have hb5' := ra_frame_ok ar hb5
  cases b5
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨o4, ho4, h⟩ := bind_ok_iff.mp h
  have ho4' := roots_after_ok (arch := arch) ho4
  cases o4 with
  | none => simp at h
  | some sp =>
  simp only at h
  obtain ⟨ms, hms, h⟩ := bind_ok_iff.mp h
  obtain ⟨hmsl, hmsv⟩ := vec_index_ok hms
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2v := add_one_ok hi2
  obtain ⟨o5, ho5, h⟩ := bind_ok_iff.mp h
  have ho5' := row_ok (arch := arch) ho5
  cases o5 with
  | none => simp at h
  | some r =>
  simp only at h
  have hloop := (reds_cold_loop_ok (arch := arch) ar asc 0#usize true h).2
  -- shapes of the ops
  have hlab : isLabelAt x.mf.ops.val kc.val = true := by
    unfold isLabelAt; rw [← ho']
    cases o with
    | none => simp at hisl
    | some mo => cases mo <;> simp at hisl ⊢
  have hyld : isYieldAt x.mf.ops.val c1e.val = true := by
    unfold isYieldAt; rw [← ho1']
    cases o1 with
    | none => simp at hcok
    | some mo =>
      cases mo <;> simp at hcok ⊢
      rename_i rs _
      cases rs <;> simp at hcok ⊢
  have hjmp : jmpToAt x.mf.ops.val (absFx x arch).labels c2e.val p.val = true := by
    unfold jmpToAt; rw [← ho2']
    cases o2 with
    | none => simp at hbok
    | some mo =>
      cases mo <;> simp at hbok ⊢
      rename_i l
      have := label_at_is_ok (arch := arch) hbok
      rw [this]
  have hpl : isLabelAt x.mf.ops.val p.val = true ∧ p.val < x.mf.ops.val.length := by
    unfold isLabelAt; rw [← ho3']
    cases o3 with
    | none => simp at hbl; subst hbl; simp at hrj
    | some mo =>
      have hp : p.val < x.mf.ops.val.length := by
        have := ho3'; rw [eq_comm, List.getElem?_eq_some_iff] at this; exact this.1
      cases mo <;> simp at hbl ⊢ <;> (try (subst hbl; simp at hrj)) <;> exact hp
  have hrej : (absFx x arch).opAtR (i.val + 1) = p.val + 1 := by
    cases bl
    · simp at hrj
    simp only [↓reduceIte] at hrj
    obtain ⟨j1, hj1, hrj⟩ := bind_ok_iff.mp hrj
    obtain ⟨j2, hj2, hrj⟩ := bind_ok_iff.mp hrj
    have hj2' := op_at_ok (arch := arch) hj2
    obtain ⟨j3, hj3, hrj⟩ := bind_ok_iff.mp hrj
    have hj3v := add_one_ok hj3
    simp only [lift, bind_ok, Result.ok.injEq] at hrj
    rw [add_one_ok hj1] at hj2'
    rw [← hj2', decide_eq_true_eq.mp hrj]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      have := hpl.2; simp [NONE] at hsmall; scalar_tac)]
    exact hj3v
  have hrsl : (absFx x arch).rootsAfter c2.val = some (ms.roots.val.filterMap (rootAbs arch.csrs)) := by
    rw [← ho4']
    simp [absFx, hmsv, List.getElem?_eq_getElem hmsl]
  have hrow : (absFx x arch).row (i.val + 1) = some (rowAbs r) := by
    rw [← hi2v, ← ho5']; rfl
  unfold redsCold
  rw [show kc.val + 1 = c1.val from hc1v.symm, absFx_ops, ← hc1ev,
    show c1e.val + 1 = c2.val from hc2v.symm, ← hc2ev, hrsl, hrow]
  simp only [hlab, hb1'.symm, hyld, hb2'.symm, hjmp, hpl.1, hrej, decide_true, ← hra', hb3'.symm,
    hb4', hb5'.symm, Bool.true_and, rowAbs, List.all_map, List.all_eq_true]
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he
  exact hloop q (Nat.zero_le _) hq

/-! ## `reds_row` -/

/-- `reds_row`'s elided shape (the moves up to the next boundary). -/
theorem reds_elided_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i i2 k : Usize}
    {next : U32} (hk : k.val = (absFx x arch).opAtR i.val) (hi2 : i2.val = i.val + 1)
    (hnx : next.val = (absFx x arch).opAtR (i.val + 1))
    (h : (if next != mach_verify.cert.NONE then
        if UScalar.cast .Usize next ≥ k then do
          let b ← mach_verify.cert.Fx.moves_ok x k (UScalar.cast .Usize next)
          if b then do
            let b1 ← mach_verify.cert.moves_locs x i i2 k (UScalar.cast .Usize next)
              mach_verify.cert.NO_REG
            if b1 then Result.ok (core.result.Result.Ok ())
            else Result.ok (core.result.Result.Err 9#u16)
          else Result.ok (core.result.Result.Err 9#u16)
        else Result.ok (core.result.Result.Err 9#u16)
      else Result.ok (core.result.Result.Err 9#u16)) = Result.ok (core.result.Result.Ok ())) :
    (decide ((absFx x arch).opAtR (i.val + 1) ≠ NONE) &&
      decide ((absFx x arch).opAtR i.val ≤ (absFx x arch).opAtR (i.val + 1)) &&
      (absFx x arch).movesOk ((absFx x arch).opAtR i.val) ((absFx x arch).opAtR (i.val + 1)) &&
      movesLocsB (absFx x arch) i.val (i.val + 1) ((absFx x arch).opAtR i.val)
        ((absFx x arch).opAtR (i.val + 1)) none) = true := by
  by_cases hn : next = mach_verify.cert.NONE
  · rw [if_neg (by simp [hn])] at h; simp at h
  rw [if_pos (by simpa using hn)] at h
  have hcv : (UScalar.cast .Usize next : Usize).val = next.val := u32_usize next
  by_cases hge : (UScalar.cast .Usize next : Usize) ≥ k
  swap
  · rw [if_neg hge] at h; simp at h
  rw [if_pos hge] at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := moves_ok_ok ar hb
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  cases b1
  · simp at h
  have hml := moves_locs_ok (arch := arch) ar asc hb1
  have hnr : avOpt (mach_verify.cert.NO_REG : U8) = none := by
    simp [avOpt, mach_verify.cert.NO_REG]; try rfl
  rw [hnr, hcv, hk, hi2, hnx] at hml
  rw [hcv, hk, hnx] at hb'
  have hne : (absFx x arch).opAtR (i.val + 1) ≠ NONE := by
    rw [← hnx]; intro c; apply hn; apply UScalar.eq_of_val_eq
    simpa [mach_verify.cert.NONE, NONE, U32.rMax] using c
  have hle : (absFx x arch).opAtR i.val ≤ (absFx x arch).opAtR (i.val + 1) := by
    rw [← hk, ← hnx, ← hcv]; scalar_tac
  simp [hne, hle, ← hb', hml]

set_option maxHeartbeats 3000000 in
theorem reds_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE) {i : Usize}
    (h : mach_verify.cert.reds_row x i = .ok (.Ok ())) :
    redsRow (absFx x arch) i.val = true := by
  unfold mach_verify.cert.reds_row at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1' := op_at_ok (arch := arch) hi1
  try simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2v := add_one_ok hi2
  obtain ⟨nx, hnx, h⟩ := bind_ok_iff.mp h
  have hnx' := op_at_ok (arch := arch) hnx
  rw [hi2v] at hnx'
  have hk : (UScalar.cast .Usize i1 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi1'
  have h0 := h
  have hrank : (absFx x arch).opAtR (i.val + 1) = (absFx x arch).opAtR i.val →
      (absFx x arch).rank (i.val + 1) < (absFx x arch).rank i.val := by
    intro he
    have heq : nx = i1 := UScalar.eq_of_val_eq (by rw [hnx', hi1', he])
    rw [if_pos heq] at h0
    obtain ⟨i3, hi3, h0⟩ := bind_ok_iff.mp h0
    obtain ⟨i4, hi4, h0⟩ := bind_ok_iff.mp h0
    have hr3 := rank_ok (arch := arch) hi3
    have hr4 := rank_ok (arch := arch) hi4
    rw [hi2v] at hr3
    by_cases hr : i3 ≥ i4
    · rw [if_pos hr] at h0; simp only [Result.ok.injEq, reduceCtorEq] at h0
    rw [← hr3, ← hr4]; exact u32_lt_of_not_ge hr
  clear h0
  by_cases heq : nx = i1 <;>
    first
    | (rw [if_neg heq] at h)
    | (rw [if_pos heq] at h
       obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
       obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
       have hr : ¬ i3 ≥ i4 := by
         intro c; rw [if_pos c] at h; simp only [Result.ok.injEq, reduceCtorEq] at h
       rw [if_neg hr] at h)
  all_goals
    obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
    have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
      rw [← hk]; simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ho' := op_ok ho
    obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
    have hi5v := add_one_ok hi5
    obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
    have ho1' := op_ok ho1
    unfold redsRow
    rw [decide_eq_true hrank, Bool.true_and, absFx_ops, ← hmv, show mend.val + 1 = i5.val from
      hi5v.symm, ← ho', ← ho1']
    by_cases hfull : ∃ reds imm l, o = some (.AluRI .Sub reds imm) ∧ o1 = some (.Jcc .Le l)
    · obtain ⟨dst, imm, l, rfl, rfl⟩ := hfull
      simp only at h ⊢
      have hml : mend.val < x.mf.ops.val.length := by
        have := ho'; rw [eq_comm, List.getElem?_eq_some_iff] at this; exact this.1
      obtain ⟨kc, hkc, h⟩ := bind_ok_iff.mp h
      have hkc' := label_pos_ok (arch := arch) hkc
      obtain ⟨i6, hi6, h⟩ := bind_ok_iff.mp h
      have hi6v : i6.val = mend.val + 2 := by
        have e := UScalar.add_equiv mend 2#usize; rw [hi6] at e; simpa using e.2.1
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      have ho2' := op_ok ho2
      obtain ⟨bk, hbk, h⟩ := bind_ok_iff.mp h
      obtain ⟨g, hg, h⟩ := bind_ok_iff.mp h
      have hg' := is_gpr_ok hg
      cases g
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨pn, hpn, h⟩ := bind_ok_iff.mp h
      have hpn' := pinned_ok ar hpn
      cases pn
      swap
      · simp at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hkn : kc = mach_verify.cert.NONE
      · simp [hkn] at h
      rw [if_pos (by simpa using hkn)] at h
      cases bk
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨i7, hi7, h⟩ := bind_ok_iff.mp h
      have hi7v : i7.val = mend.val + 3 := by
        have e := UScalar.add_equiv mend 3#usize; rw [hi7] at e; simpa using e.2.1
      try simp only [lift, bind_ok] at h
      by_cases hn3 : nx = UScalar.cast .U32 i7
      swap
      · rw [if_neg hn3] at h; simp at h
      rw [if_pos hn3] at h
      obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
      have hb2' := moves_ok_ok ar hb2
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
      cases b3
      · simp at h
      have hb3' := moves_locs_ok (arch := arch) ar asc hb3
      simp only [↓reduceIte] at h
      try simp only [lift, bind_ok] at h
      obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
      cases b4
      · simp at h
      have hb4' := reds_cold_ok (arch := arch) ar asc hsmall hb4
      -- assemble
      have hdst : dst.val < 32 := by simpa using hg'.symm
      have hav : avOpt dst = some dst.val := by simp [avOpt]; omega
      have hkcv : (UScalar.cast .Usize kc : Usize).val = labelPos (absFx x arch).labels l.val := by
        rw [u32_usize]; exact hkc'
      have hkcn : labelPos (absFx x arch).labels l.val ≠ NONE := by
        rw [← hkc']; intro c; apply hkn; apply UScalar.eq_of_val_eq
        simpa [mach_verify.cert.NONE, NONE, U32.rMax] using c
      have hlab : isLabelAt x.mf.ops.val (mend.val + 2) = true := by
        unfold isLabelAt; rw [← hi6v, ← ho2']
        cases o2 with
        | none => simp at hbk
        | some mo => cases mo <;> simp at hbk ⊢
      have hnx3 : (absFx x arch).opAtR (i.val + 1) = mend.val + 3 := by
        rw [← hnx', hn3, ← hi7v]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [NONE] at hsmall; scalar_tac)
      rw [hav, hk] at hb3'
      rw [hk] at hb2'
      rw [hkcv, hi6v, hk] at hb4'
      try simp only [absFx_arch] at hpn'
      simp only [decide_eq_true hdst, ← hpn', Bool.not_false, hkcn, hlab, hnx3, ← hb2', hb3',
        hb4', decide_true, ne_eq, not_false_eq_true, Bool.true_and, Bool.and_true]
      rw [Bool.and_eq_true]
      refine ⟨by simp [absFx_arch, ← hpn'], ?_⟩
      rw [hi2v] at hb3'; exact hb3'
    · rcases o with _ | mo
      · simp only at h ⊢; exact reds_elided_ok ar asc hk hi2v hnx' h
      rcases o1 with _ | mo1
      · cases mo <;> simp only at h ⊢ <;> exact reds_elided_ok ar asc hk hi2v hnx' h
      cases mo with
      | AluRI ao dst imm =>
        cases mo1 with
        | Jcc c l =>
          cases ao with
          | Sub =>
            cases c with
            | Le => exact absurd ⟨dst, imm, l, rfl, rfl⟩ hfull
            | _ => (simp only at h ⊢; exact reds_elided_ok ar asc hk hi2v hnx' h)
          | _ => (simp only at h ⊢; exact reds_elided_ok ar asc hk hi2v hnx' h)
        | _ => (simp only at h ⊢; exact reds_elided_ok ar asc hk hi2v hnx' h)
      | _ => (simp only at h ⊢; exact reds_elided_ok ar asc hk hi2v hnx' h)

end

end BeamcProofs.Sim.F0.CertBridge
